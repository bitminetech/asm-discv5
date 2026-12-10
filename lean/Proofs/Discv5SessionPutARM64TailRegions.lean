import Proofs.Discv5SessionPutARM64AllCode
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

def TailDataRegion (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 21)) 16 p ∨
  Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 22)) 16 p ∨
  Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 28)+24#64) 8 p ∨
  Discv5.Copy.ARM64.Within s.sp 96 p ∨
  Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 112 p

theorem offset_contained (base : Address) (off i size : Nat) (bound : off+i < size) :
    Discv5.Copy.ARM64.Within base size (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  refine ⟨off+i,bound,?_⟩
  simp only [BitVec.ofNat_add,BitVec.add_assoc]

theorem tail_event_regions (base : Address) (s : State) :
    ∀ e ∈ writeEvents base s, ∀ p w,
      (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ i < w,
      TailDataRegion s (p + BitVec.ofNat 64 i) := by
  intro e he p w access i hi
  simp only [writeEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (h | h) | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at access <;>
      rcases access with ⟨rfl,rfl⟩
    all_goals first
      | exact Or.inl ⟨i,hi,rfl⟩
      | exact Or.inr (Or.inl ⟨i,hi,rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))
      | (right; right; right; right; apply offset_contained; omega)
  · simp [restoreEvents,restoreOffset] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp at access <;> rcases access with ⟨rfl,rfl⟩
    all_goals right; right; right; left; apply offset_contained; omega
  · rcases h with rfl | rfl <;>
      simp at access <;>
      rcases access with ⟨rfl,rfl⟩
    right; right; right; left; exact ⟨i,by omega,rfl⟩
def EntryTailDataRegion (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (s.readReg64 .x3) 16 p ∨
  Discv5.Copy.ARM64.Within (s.readReg64 .x4) 16 p ∨
  Discv5.Copy.ARM64.Within (s.readReg64 .x0+24#64) 8 p ∨
  Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
  Discv5.Copy.ARM64.Within (selectedAtEntry s) 112 p

theorem entry_tail_data_regions {base stop : Address} {a b za zb : State} {trace : List Access}
    (loans : EntryEventLoans base stop a b trace za zb) :
    ∃ pre tail : List Access, trace = pre ++ tail ∧
      ∀ e ∈ tail, ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
        ∀ i < w, EntryTailDataRegion a (p+BitVec.ofNat 64 i) := by
  obtain ⟨ta,tb,ua,ub,head,mid,tail,eq,_,_,_,_,_,_,_,_,_,_,_,_,_,eqA,_,_,_,_,_,_,_,k21,k22,k23,k28,sp⟩ := loans
  refine ⟨head++mid,tail,eq,?_⟩
  intro e he p w access i hi
  have h := tail_event_regions base ua e (eqA ▸ he) p w access i hi
  unfold TailDataRegion at h
  rw [k21,k22,k23,k28,sp] at h
  exact h
end Discv5.SessionPut.ARM64
