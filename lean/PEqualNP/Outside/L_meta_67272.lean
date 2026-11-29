import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67272_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [8, 18]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 24]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [19, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_67272_aux

theorem PEqualNP.Outside.L_meta_67272 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48926455597 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67272_aux.witness, PEqualNP.Outside.L_meta_67272_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
