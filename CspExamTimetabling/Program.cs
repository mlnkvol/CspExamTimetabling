using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;

namespace CspExamTimetabling
{
    public sealed class Course
    {
        public string Name { get; }
        public HashSet<string> StudentIds { get; } = new();
        public string Teacher { get; }
        public HashSet<int> TeacherAvailableSlots { get; }

        public Course(string name, IEnumerable<string> studentIds, string teacher, IEnumerable<int>? availableSlots = null)
        {
            Name = name;
            foreach (var s in studentIds) StudentIds.Add(s);
            Teacher = teacher;
            TeacherAvailableSlots = availableSlots != null ? new HashSet<int>(availableSlots) : new HashSet<int>();
        }

        public int Enrollment => StudentIds.Count;
        public override string ToString() => $"{Name} (|S|={Enrollment}, {Teacher})";
    }

    public sealed class Room
    {
        public string Name { get; }
        public int Capacity { get; }
        public Room(string name, int capacity) { Name = name; Capacity = capacity; }
        public override string ToString() => $"{Name} (cap={Capacity})";
    }

    public sealed class Timeslot
    {
        public int Id { get; }             
        public string Label { get; }       
        public Timeslot(int id, string label) { Id = id; Label = label; }
        public override string ToString() => $"{Id}: {Label}";
    }

    public readonly struct SlotRoom
    {
        public readonly int TimeslotId;
        public readonly int RoomIndex;
        public SlotRoom(int t, int r) { TimeslotId = t; RoomIndex = r; }
        public override string ToString() => $"[ts={TimeslotId}, roomIdx={RoomIndex}]";
    }

    public sealed class ExamVar
    {
        public int Index { get; }
        public Course Course { get; }
        public List<SlotRoom> Domain { get; } = new();   
        public List<int> Neighbors { get; } = new();     

        public ExamVar(int index, Course course) { Index = index; Course = course; }
        public override string ToString() => $"X{Index}:{Course.Name}";
    }

    public sealed class TimetableCsp
    {
        private readonly List<Course> _courses;
        private readonly List<Room> _rooms;
        private readonly List<Timeslot> _timeslots;

        private readonly List<ExamVar> _vars = new();
        private readonly SlotRoom?[] _assignments;
        private readonly bool[,] _roomBusy; 

        public int AssignmentsTried { get; private set; }
        public int Backtracks { get; private set; }

        public TimetableCsp(List<Course> courses, List<Room> rooms, List<Timeslot> timeslots)
        {
            _courses = courses;
            _rooms = rooms;
            _timeslots = timeslots;
            _assignments = new SlotRoom?[courses.Count];
            _roomBusy = new bool[_timeslots.Count, _rooms.Count];

            BuildVariablesAndNeighbors();
            InitializeDomains();
        }

        private void BuildVariablesAndNeighbors()
        {
            for (int i = 0; i < _courses.Count; i++)
                _vars.Add(new ExamVar(i, _courses[i]));

            for (int i = 0; i < _vars.Count; i++)
            {
                for (int j = i + 1; j < _vars.Count; j++)
                {
                    bool shareStudents = _vars[i].Course.StudentIds.Overlaps(_vars[j].Course.StudentIds);
                    if (shareStudents)
                    {
                        _vars[i].Neighbors.Add(j);
                        _vars[j].Neighbors.Add(i);
                    }
                }
            }
        }

        private void InitializeDomains()
        {
            for (int i = 0; i < _vars.Count; i++)
            {
                var v = _vars[i];
                foreach (var ts in _timeslots)
                {
                    if (v.Course.TeacherAvailableSlots.Count > 0 && !v.Course.TeacherAvailableSlots.Contains(ts.Id))
                        continue;

                    foreach (var (room, rIdx) in _rooms.Select((room, idx) => (room, idx)))
                    {
                        if (room.Capacity >= v.Course.Enrollment)
                            v.Domain.Add(new SlotRoom(ts.Id, rIdx));
                    }
                }

                if (v.Domain.Count == 0)
                    throw new ArgumentException($"Курс {v.Course.Name}: порожнiй домен (замала кiлькiсть слотiв/аудиторiй або capacity).");
            }
        }

        private bool IsConsistent(int varIdx, SlotRoom val)
        {
            if (_roomBusy[val.TimeslotId, val.RoomIndex]) return false;
            foreach (var n in _vars[varIdx].Neighbors)
            {
                var nAss = _assignments[n];
                if (nAss.HasValue && nAss.Value.TimeslotId == val.TimeslotId)
                    return false;
            }

            if (_vars[varIdx].Course.TeacherAvailableSlots.Count > 0 &&
                !_vars[varIdx].Course.TeacherAvailableSlots.Contains(val.TimeslotId))
                return false;

            return true;
        }

        private bool ForwardCheck(int varIdx, SlotRoom val, List<(int varIdx, SlotRoom removed)> trail)
        {
            _roomBusy[val.TimeslotId, val.RoomIndex] = true;

            for (int i = 0; i < _vars.Count; i++)
            {
                if (_assignments[i].HasValue) continue;
                var dom = _vars[i].Domain;
                for (int k = dom.Count - 1; k >= 0; k--)
                {
                    var cand = dom[k];
                    if (cand.TimeslotId == val.TimeslotId && cand.RoomIndex == val.RoomIndex)
                    {
                        trail.Add((i, cand));
                        dom.RemoveAt(k);
                    }
                }
                if (dom.Count == 0) return false;
            }

            foreach (var n in _vars[varIdx].Neighbors)
            {
                if (_assignments[n].HasValue) continue;
                var dom = _vars[n].Domain;
                for (int k = dom.Count - 1; k >= 0; k--)
                {
                    var cand = dom[k];
                    if (cand.TimeslotId == val.TimeslotId)
                    {
                        trail.Add((n, cand));
                        dom.RemoveAt(k);
                    }
                }
                if (dom.Count == 0) return false;
            }

            return true;
        }

        private void UndoForwardCheck(SlotRoom val, List<(int varIdx, SlotRoom removed)> trail)
        {
            for (int i = trail.Count - 1; i >= 0; i--)
            {
                var (vidx, sr) = trail[i];
                _vars[vidx].Domain.Add(sr);
            }
            _roomBusy[val.TimeslotId, val.RoomIndex] = false;
        }

        private int SelectUnassignedVariable()
        {
            int best = -1;
            int bestDom = int.MaxValue;

            for (int i = 0; i < _vars.Count; i++)
            {
                if (_assignments[i].HasValue) continue;
                int d = _vars[i].Domain.Count;
                if (d < bestDom)
                {
                    bestDom = d;
                    best = i;
                }
            }

            return best;
        }

        private IEnumerable<SlotRoom> OrderDomainValuesLCV(int varIdx)
        {
            var impacts = new List<(SlotRoom val, int impact)>();
            var neighbors = _vars[varIdx].Neighbors.Where(n => !_assignments[n].HasValue).ToArray();

            foreach (var val in _vars[varIdx].Domain)
            {
                int impact = 0;

                foreach (var n in neighbors)
                {
                    impact += _vars[n].Domain.Count(sr => sr.TimeslotId == val.TimeslotId);
                }

                for (int i = 0; i < _vars.Count; i++)
                {
                    if (_assignments[i].HasValue || i == varIdx) continue;
                    impact += _vars[i].Domain.Count(sr => sr.TimeslotId == val.TimeslotId && sr.RoomIndex == val.RoomIndex);
                }

                impacts.Add((val, impact));
            }

            return impacts.OrderBy(t => t.impact).Select(t => t.val);
        }

        public bool Solve()
        {
            if (_assignments.All(a => a.HasValue)) return true;

            int varIdx = SelectUnassignedVariable();
            if (varIdx == -1) return true;

            foreach (var val in OrderDomainValuesLCV(varIdx))
            {
                if (!IsConsistent(varIdx, val)) continue;

                AssignmentsTried++;
                _assignments[varIdx] = val;

                var trail = new List<(int varIdx, SlotRoom removed)>();
                bool ok = ForwardCheck(varIdx, val, trail);

                if (ok && Solve())
                    return true;

                UndoForwardCheck(val, trail);
                _assignments[varIdx] = null;
                Backtracks++;
            }

            return false;
        }

        public void PrintInput()
        {
            Console.WriteLine("КУРСИ:");
            for (int i = 0; i < _courses.Count; i++)
                Console.WriteLine($"  [{i}] {_courses[i]}");

            Console.WriteLine("\nАУДИТОРIЇ:");
            for (int i = 0; i < _rooms.Count; i++)
                Console.WriteLine($"  ({i}) {_rooms[i]}");

            Console.WriteLine("\nТАЙМСЛОТИ:");
            foreach (var ts in _timeslots) Console.WriteLine($"  {ts}");
            Console.WriteLine();
        }

        public void PrintSolution()
        {
            Console.WriteLine("ЗНАЙДЕНИЙ РОЗКЛАД:");
            for (int i = 0; i < _vars.Count; i++)
            {
                var ass = _assignments[i];
                if (!ass.HasValue)
                {
                    Console.WriteLine($"  {_vars[i].Course.Name}: <не призначено>");
                    continue;
                }
                var sr = ass.Value;
                var ts = _timeslots.First(t => t.Id == sr.TimeslotId);
                var room = _rooms[sr.RoomIndex];
                Console.WriteLine($"  {_vars[i].Course.Name,-20} -> {ts.Label,-18} | {room.Name} (cap={room.Capacity})");
            }
        }
    }

    public static class Program
    {
        static void Main()
        {
            var (courses, rooms, slots) = BuildDemoInstance();

            var csp = new TimetableCsp(courses, rooms, slots);
            csp.PrintInput();

            var sw = Stopwatch.StartNew();
            bool ok = csp.Solve();
            sw.Stop();

            if (!ok)
            {
                Console.WriteLine("Розв’язок не знайдено (перевiр домени/обмеження).");
                return;
            }

            csp.PrintSolution();
            Console.WriteLine($"\nСпроб призначень: {csp.AssignmentsTried}");
            Console.WriteLine($"К-сть вiдкатiв:   {csp.Backtracks}");
            Console.WriteLine($"Час:              {sw.ElapsedMilliseconds} мс");
        }

        private static (List<Course> courses, List<Room> rooms, List<Timeslot> slots) BuildDemoInstance()
        {
            var S = Enumerable.Range(1, 12).Select(i => $"S{i}").ToArray();

            var courses = new List<Course>
            {
                new Course("Discrete Math",    new[]{ S[0],S[1],S[2],S[3],S[4],S[5] }, "Dr. Ada",   new[]{0,1,2}),
                new Course("Algorithms",       new[]{ S[2],S[3],S[6],S[7],S[8]      }, "Dr. Knuth",new[]{1,2,3}),
                new Course("Databases",        new[]{ S[0],S[4],S[6],S[9],S[10]     }, "Dr. Codd", new[]{0,2,3}),
                new Course("Operating Sys",    new[]{ S[1],S[5],S[7],S[8],S[11]     }, "Dr. Tanen",new[]{0,1,3}),
                new Course("Computer Networks",new[]{ S[0],S[3],S[6],S[8]           }, "Dr. Cerf", new[]{1,2,3}),
                new Course("AI Basics",        new[]{ S[2],S[4],S[5],S[9],S[10],S[11]}, "Dr. Turing",new[]{0,2,3}),
            };

            var rooms = new List<Room>
            {
                new Room("A101", 4),
                new Room("B202", 6),
                new Room("C303", 10),
            };

            var slots = new List<Timeslot>
            {
                new Timeslot(0, "Day1 09:00"),
                new Timeslot(1, "Day1 13:00"),
                new Timeslot(2, "Day2 09:00"),
                new Timeslot(3, "Day2 13:00"),
            };

            return (courses, rooms, slots);
        }
    }
}
