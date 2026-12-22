import ImportedProofs.Secp256k1Sign.WhoSearchARM64
import ImportedProofs.Secp256k1Sign.RecordReturnPathARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {l : LinkLayout} {s t u z : State} {i k : Input}
    {xs : List RequestFind.ARM64.Access}

open Crypto.HMACSHA256.ARM64 (frameMem)
open Discv5.RecordBuild.ARM64 (RestoreGrant)
open Discv5.RecordChange.ARM64 (frame_slots)

def idleEvents (l : LinkLayout) (i : Input) (s t : State) :=
  prefixEvents l i s t ++ [decodedEvents (block l .exit) (dispatch l i t)]

def earlyResult (l : LinkLayout) (i : Input) (t : State) :=
  runDecoded (block l .exit) (dispatch l i t)

def ExitAccess (v : State) :=
  v.spAligned = true ∧
    ∀ b : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * b.val)) 8 = true

theorem Arrived.access (x : Arrived l s i t xs) (left : Opening l s i)
    (grant : RestoreGrant s) : ExitAccess (dispatch l i t) := by
  obtain ⟨_,_,sp,_,_,_,mem,_⟩ := entry_shape l s left.start.save
  refine ⟨by simpa [State.spAligned,x.gate.sp] using grant.aligned,?_⟩
  intro b
  rw [x.gate.sp,x.check.mem]
  apply Eq.trans _ (grant.readable b)
  apply canRead_cells_eq
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← mem]
  apply x.run.safe.2.1
  unfold RequestFind.ARM64.stack
  rw [sp]
  have := b.isLt
  simp only [Discv5.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

structure Ignored (l : LinkLayout) (s : State) (i : Input) (t : State)
    (xs : List RequestFind.ARM64.Access) : Prop where
  before : Arrived l s i t xs
  skip : waiting i = none
  position : (dispatch l i t).pc = s.pc + 556
  returned : Returned s (earlyResult l i t)
  correct : ∀ code, Correct i code (earlyResult l i t).mem

theorem Arrived.ignore (x : Arrived l s i t xs) (left : Opening l s i)
    (skip : waiting i = none) (restore : ExitAccess (dispatch l i t)) : Ignored l s i t xs := by
  have ok := fun code => x.gate.idle (l := l) (code := code) skip left.valid x.kept
    (by simpa [State.spAligned] using restore.1) restore.2
  exact ⟨x,skip,(ok (fun _ => False)).1,(ok (fun _ => False)).2.2.1,fun code => (ok code).2.1⟩

theorem Opening.ignored_pair (left : Opening l s i) (right : Opening l u k)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k)
    (skip : waiting i = none) (ret : RestoreGrant s) (ret' : RestoreGrant u)
    (back : s.readReg64 .lr = u.readReg64 .lr) :
    ∃ t z xs, Ignored l s i t xs ∧ Ignored l u k z xs ∧
      xs.length ≤ 3192 ∧ idleEvents l i s t = idleEvents l k u z := by
  obtain ⟨t,z,xs,x,y,limit,next⟩ := left.pair right pc sp pub
  have r := x.access left ret
  have d := y.access right ret'
  have link : (dispatch l i t).mem.read64 ((dispatch l i t).sp + 8) =
      (dispatch l k z).mem.read64 ((dispatch l k z).sp + 8) :=
    (frame_slots x.gate.saved x.gate.sp 1).trans (back.trans (frame_slots y.gate.saved y.gate.sp 1).symm)
  refine ⟨t,z,xs,x.ignore left skip r,y.ignore right (pub.waiting_eq.symm.trans skip) d,limit,?_⟩
  rw [idleEvents,idleEvents,x.same y left right pc sp pub,exit_decoded,
    leave_events _ r.1 r.2,leave_events _ d.1 d.2,link,next,x.gate.sp,y.gate.sp,sp]

end Discv5.OnWhoareyou.ARM64
