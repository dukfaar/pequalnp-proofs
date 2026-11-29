import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80260_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [13, 19]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [0, 21]⟩, ⟨.or, [11, 22]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [12, 24]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [22, 26]⟩, ⟨.and, [25, 27]⟩], 28⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_80260_aux

theorem PEqualNP.Outside.L_meta_80260 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9796900486 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80260_aux.witness, PEqualNP.Outside.L_meta_80260_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
