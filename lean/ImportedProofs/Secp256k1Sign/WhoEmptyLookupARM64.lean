import ImportedProofs.Secp256k1Sign.WhoEmptyCodeARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

open Discv5.RequestFind.ARM64 (Entry callerCode calleeCode stack context needle needleLoan
  table tableLoan contextLoan returnPC)

private theorem apart {x y : Baseline.Region}
    (h : x.base.toNat + x.size ≤ y.base.toNat ∨ y.base.toNat + y.size ≤ x.base.toNat) :
    x.Disjoint y := by
  intro q h₁ h₂
  unfold Baseline.Region.Contains at *
  omega

theorem context_address : context entered = 393224 := by
  rw [context,shape.2.2.2.1]
  decide

theorem context_word : entered.mem.read64 393224 = 65536 := by
  rw [shape.2.2.2.2.2.1]
  decide +kernel

theorem table_address : table entered = 298672 := by
  rw [table,context_address,context_word]
  decide +kernel

theorem entry : Entry entered := by
  obtain ⟨pc,lr,sp,x,y,m,st⟩ := shape
  have code₁ : callerCode entered = ⟨2088448,144⟩ := by rw [callerCode,pc]
  have code₂ : calleeCode entered = ⟨2081072,44⟩ := by rw [calleeCode,pc]; rfl
  have stackEq : stack entered = ⟨917408,96⟩ := by rw [stack,sp]; rfl
  have back : returnPC entered = 2097192 := lr
  have caller := lookup_loaded
  have child := compare_loaded
  refine ⟨st,?_,?_,?_,?_,?_,apart ?_,?_,?_,fun _ _ => readable _,?_,?_,?_,?_,?_,?_,
    fun _ _ => readable _,fun _ _ => readable _,fun _ _ _ _ _ => readable _,
    apart ?_,apart ?_,apart ?_,apart ?_,apart ?_,?_,?_,?_⟩
  · rw [pc]; exact caller
  · rw [pc]; exact child
  · rw [code₁]; unfold Baseline.Region.Valid; decide
  · rw [code₂]; unfold Baseline.Region.Valid; decide
  · rw [pc]; decide
  · rw [code₁,code₂]; decide
  · rw [sp]; decide
  · rw [sp]; decide
  · rw [stackEq,m]
    apply writeWords_canWrite _ _ _ 12
  · rw [x]; decide
  · rw [needleLoan,needle,y]; unfold Baseline.Region.Valid; decide
  · rw [context_address,context_word]; decide +kernel
  · rw [table_address]; decide
  · rw [context_address,m]
    apply writeWords_canRead _ _ _ 12
    decide +kernel
  · rw [code₁,stackEq]; decide
  · rw [code₂,stackEq]; decide
  · rw [contextLoan,context_address,stackEq]; decide
  · rw [needleLoan,needle,y,stackEq]; decide
  · rw [tableLoan,table_address,stackEq]; decide +kernel
  · rw [code₁,code₂,back]; unfold Baseline.Region.Contains; decide
  · rw [back]; decide
  · rw [back]; exact (code_word _ (by decide) (by decide)).1

end Discv5.OnWhoareyou.ARM64.Example
