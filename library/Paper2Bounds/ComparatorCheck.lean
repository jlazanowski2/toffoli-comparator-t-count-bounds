import Paper2Bounds.ComparatorBounds

/- Exact circuit bounds for the reversible k-bit comparator at k = 8, 16, 32, 64
   (contributed by Astra in review and integrated into the Paper2Bounds library).
   Each numeric exclusion is reduced by the Lean kernel via Counting.exclude. -/
namespace Paper2Bounds

theorem cmp_8_certified {a : Nat} {circ : Circuit (2 * 8 + 1 + a)}
    (h : ImplementsCMP 8 a circ) : 19 ≤ tCount circ :=
  Counting.exclude (comparator_covers (by decide) h) 2 (by decide +kernel)

theorem cmp_16_certified {a : Nat} {circ : Circuit (2 * 16 + 1 + a)}
    (h : ImplementsCMP 16 a circ) : 37 ≤ tCount circ :=
  Counting.exclude (comparator_covers (by decide) h) 4 (by decide +kernel)

theorem cmp_32_certified {a : Nat} {circ : Circuit (2 * 32 + 1 + a)}
    (h : ImplementsCMP 32 a circ) : 73 ≤ tCount circ :=
  Counting.exclude (comparator_covers (by decide) h) 8 (by decide +kernel)

theorem cmp_64_certified {a : Nat} {circ : Circuit (2 * 64 + 1 + a)}
    (h : ImplementsCMP 64 a circ) : 144 ≤ tCount circ :=
  Counting.exclude (comparator_covers (by decide) h) 15 (by decide +kernel)

end Paper2Bounds
