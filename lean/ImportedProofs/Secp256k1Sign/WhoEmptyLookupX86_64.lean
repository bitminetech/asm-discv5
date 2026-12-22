import ImportedProofs.Secp256k1Sign.WhoEmptyCodeX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

open Discv5.RequestFind.X86_64 (Entry Authority Readable Executable callerCode calleeCode
  stack table context needle needleLoan tableLoan contextLoan returnSlot continuation)

theorem context_address : context entered = 393224 := by
  rw [context,shape.2.2.2.1]
  decide

theorem context_word : entered.mem.readSize .q 393224 = 65536 := by
  let m : Mem := ⟨[(393226,1)]⟩
  have bytes : ∀ i : Fin 8,
      Empty.byte (393224 + BitVec.ofNat 64 i.val) = m.read (393224 + BitVec.ofNat 64 i.val) := by
    unfold m
    decide +kernel
  refine Eq.trans (b := m.readSize .q 393224) ?_ (by unfold m; decide +kernel)
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  refine Eq.trans (initial _ ?_) (bytes ⟨i,hi⟩)
  change (393224#64 + BitVec.ofNat 64 i).toNat < 526336
  rw [index (by omega)]
  omega

theorem table_address : table entered = 298672 := by
  rw [table,context_address,context_word]
  decide +kernel

def authority : Authority := ⟨⟨fun _ => True,Empty.code⟩,fun q => q.toNat < 1048576⟩

private theorem readable {x : Region} (h : x.base.toNat + x.size ≤ 2^47) :
    Readable authority.toAuthority x :=
  fun _ b => ⟨trivial,canonical_low _ (lt_of_lt_of_le b.2 h)⟩

private theorem executable {x : Region} (lo : 1048576 ≤ x.base.toNat)
    (hi : x.base.toNat + x.size ≤ 2^47) : Executable authority.toAuthority x :=
  fun _ b => ⟨lo.trans b.1,canonical_low _ (lt_of_lt_of_le b.2 hi)⟩

private theorem apart {x y : Region}
    (h : x.base.toNat + x.size ≤ y.base.toNat ∨ y.base.toNat + y.size ≤ x.base.toNat) :
    x.Disjoint y := by
  intro q h₁ h₂
  unfold Region.Contains at *
  omega

theorem entry : Entry authority entered := by
  obtain ⟨pc,lr,sp,x,y,_,st⟩ := shape
  have code₁ : callerCode entered = ⟨2089552,RequestFind.Image.x86_64.length⟩ := by rw [callerCode,pc]
  have code₂ : calleeCode entered = ⟨2082176,Model.ByteEqual.Image.x86_64Bytes.length⟩ := by rw [calleeCode,pc]; rfl
  have stackEq : stack entered = ⟨917448,64⟩ := by rw [stack,sp]; rfl
  refine ⟨st,?_,?_,?_,?_,?_,apart ?_,?_,?_,?_,?_,?_,?_,?_,executable ?_ ?_,executable ?_ ?_,
    readable ?_,readable ?_,readable ?_,readable ?_,?_,readable ?_,?_,?_,?_,?_⟩
  · rw [pc]; exact lookup_loaded
  · rw [pc]; exact compare_loaded
  · rw [code₁]; unfold Region.Valid; decide +kernel
  · rw [code₂]; unfold Region.Valid; decide +kernel
  · rw [pc]; decide
  · rw [code₁,code₂]; decide +kernel
  · rw [sp]; decide
  · rw [sp]; decide
  · decide +kernel
  · rw [returnSlot,sp]; unfold Region.Valid; decide
  · rw [x]; decide
  · rw [needleLoan,needle,y]; unfold Region.Valid; decide
  · rw [context_address,context_word]; decide +kernel
  · rw [code₁]; decide
  · rw [code₁]; decide +kernel
  · rw [code₂]; decide
  · rw [code₂]; decide +kernel
  · rw [contextLoan,context_address]; decide
  · rw [needleLoan,needle,y]; decide
  · rw [tableLoan,table_address]; decide +kernel
  · rw [stackEq]; decide
  · rw [stackEq]; exact fun _ h => lt_of_lt_of_le h.2 (by decide)
  · rw [returnSlot,sp]; decide
  · rw [stackEq,code₁,code₂,contextLoan,context_address,needleLoan,needle,y,tableLoan,table_address,returnSlot,sp]
    intro q b
    exact ⟨apart (by decide +kernel) q b,apart (by decide +kernel) q b,
      apart (by decide +kernel) q b,apart (by decide +kernel) q b,
      apart (by decide +kernel) q b,apart (by decide +kernel) q b⟩
  · rw [lr]; decide +kernel
  · rw [lr]; change 1048576 ≤ (2097181#64).toNat; decide
  · rw [code₁,code₂,lr]; unfold Region.Contains; decide +kernel

end Discv5.OnWhoareyou.X86_64.Example
