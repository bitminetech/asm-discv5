import ImportedProofs.Secp256k1Sign.WhoCheckedARM64
import ImportedProofs.Secp256k1Sign.WhoGuard
import ImportedProofs.Secp256k1Sign.WhoStopARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : State} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha copy : BitVec 64} {calls : BranchWords} {tr xs : List InstructionObservation}


open Crypto.HMACSHA256.ARM64 (frameMem)
open Discv5.Random.ARM64 (callerCounterRegion callerOutputRegion)
open Discv5.RecordBuild.ARM64 (RestoreGrant)

variable {ts : List RequestFind.ARM64.Access}

def SavedCells (s t : State) :=
  CellsOnRange t.mem (frameMem s 96) (s.sp - 96) 96

theorem Opening.free (h : Opening l s i) (b : Nat) (hb : b < 96) :
    ¬held i (s.sp - 96 + BitVec.ofNat 64 b) := by
  intro hit
  have bad := (h.outside _ (.inl hit)).1
  rw [show s.sp - 96 + BitVec.ofNat 64 b - (s.sp - 96) = BitVec.ofNat 64 b by bv_omega,
    BitVec.toNat_ofNat] at bad
  omega

theorem Arrived.cells (h : Arrived l s i t ts) (o : Opening l s i) :
    SavedCells s (dispatch l i t) := by
  obtain ⟨_,_,sp,_,_,_,mem,_⟩ := entry_shape l s o.start.save
  intro b hb
  rw [h.check.mem,← mem]
  apply h.run.safe.2.1
  unfold RequestFind.ARM64.stack
  rw [sp]
  simp only [Discv5.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem ScalarStart.cells (h : ScalarStart l s i j sha copy calls u)
    (run : Sampled l s i j sha copy calls u x y xs tr)
    (o : Opening l s i) (saved : SavedCells s u) : SavedCells s y := by
  obtain ⟨draw,point,key,_⟩ := run
  have keep := (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ h.grant draw.1).1
  have count : callerCounterRegion u = i.layout.cursor := by
    unfold callerCounterRegion
    rw [h.site.source]
    rfl
  have dst : Crypto.Secp256k1.PublicKey.ARM64.output (invokeSite l .publicKey x) = pointArea i := by
    rw [Crypto.Secp256k1.PublicKey.ARM64.output,point.output]
    rfl
  intro b hb
  let q := s.sp - 96 + BitVec.ofNat 64 b
  obtain ⟨cursor,output,buf⟩ := outside_held o.valid (o.free b hb)
  have first : ¬(callerStackRegion u).Contains q := by
    rw [callerStackRegion,h.site.stack]
    exact below_saved (s.sp - 96) 608 b (by omega)
  have second : ¬(frame (invokeSite l .publicKey x)).Contains q := by
    rw [frame,point.stack]
    exact below_saved (s.sp - 96) 1312 b (by omega)
  rw [← count] at cursor
  rw [← dst] at output
  have free : ¬(callerOutputRegion u).Contains q := by rw [h.site.dest]; exact buf .key
  have same := key.frame q (fun hit => hit.elim second output)
  rw [(h.point draw).2] at same
  exact same.trans ((keep q first cursor free).trans (saved b hb))

theorem Checked.cells (h : Checked l s i j sha copy calls t x y ts xs tr)
    (o : AnswerEntry l s i j sha copy calls) : SavedCells s y := by
  have read := (o.access _ _ h.arrived).1
  apply h.start.cells h.sampled o.opening
  unfold SavedCells drawEntry
  rw [(h.arrived.gate.draw o.wait read l).2]
  exact h.arrived.cells o.opening

theorem SavedCells.restore (h : SavedCells s v) (sp : v.sp = s.sp - 96)
    (rights : RestoreGrant s) : RecordChange.ARM64.StackSaved s v ∧ ExitAccess v := by
  refine ⟨fun b hb => read8_of_cell _ (h b hb),by simpa [State.spAligned,sp] using rights.aligned,?_⟩
  intro b
  rw [sp]
  apply Eq.trans _ (rights.readable b)
  apply canRead_cells_eq
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by have := b.isLt;omega)

end Discv5.OnWhoareyou.ARM64
