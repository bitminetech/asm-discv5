import ImportedProofs.Secp256k1Sign.DatagramFinishARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {base : Word}

variable {h : Handler}

structure Tail (l : LinkLayout) (s : State) (h : Handler) (t : State) : Prop where
  pc : t.pc = resume s.pc h
  live : t.status = .Running
  stack : t.sp = s.sp-96
  code : (image l s.pc).CodeLoaded t.mem
  saved : RecordChange.ARM64.StackSaved s t
  read : BlockAccess t .exit

theorem Tail.exit_site (a : Tail l s h t) : AtSite s.pc (s.sp-96) .exit (rejoin l h t) := by
  rw [rejoin_effect l s.pc h t a.pc]
  exact ⟨rfl,a.stack,a.live,a.read⟩

theorem Tail.close (a : Tail l s h t) (frame : SaveAccess s) :
    let w := rejoin l h t
    let z := runDecoded (block l .exit) w
    ReturnPath l s.pc t h ∧ LocalRun l s.pc .exit w ∧
      RecordBuild.ARM64.Returned s z ∧ z.mem = t.mem := by
  obtain ⟨path,pc,mem,sp,live⟩ := return_path h a.pc a.live a.code
  have acc : (rejoin l h t).spAligned = true ∧
      ∀ j : Fin 12, (rejoin l h t).mem.canRead
        ((rejoin l h t).sp + BitVec.ofNat 64 (8 * j.val)) 8 = true := a.exit_site.access
  have saved : RecordChange.ARM64.StackSaved s (rejoin l h t) := by
    rw [rejoin_effect l s.pc h t a.pc];exact a.saved
  obtain ⟨run,abi,keep⟩ := finish frame pc (sp.trans a.stack) live
    (by simpa [State.spAligned] using acc.1) acc.2 saved
    (show (image l s.pc).CodeLoaded (rejoin l h t).mem by rw [mem];exact a.code)
  exact ⟨path,run,abi,keep.trans mem⟩

def tailEvents (l : LinkLayout) (h : Handler) (t : State) :=
  (match h with
    | .message => decodedEvents (block l .afterMessage) t
    | .whoareyou => decodedEvents (block l .afterChallenge) t
    | .handshake => [],
   decodedEvents (block l .exit) (rejoin l h t))

theorem Tail.public {v : State} (a : Tail l s h t) (c : Tail l u h v)
    (pc : s.pc = u.pc) (stack : s.sp = u.sp) (back : s.readReg64 .lr = u.readReg64 .lr) :
    tailEvents l h t = tailEvents l h v := by
  have site : AtSite s.pc (s.sp-96) .exit (rejoin l h v) := by rw [pc,stack];exact c.exit_site
  have finishEq := a.exit_site.public site l (by
    change (rejoin l h t).mem.read64 ((rejoin l h t).sp+8) =
      (rejoin l h v).mem.read64 ((rejoin l h v).sp+8)
    rw [rejoin_effect l s.pc h t a.pc,rejoin_effect l u.pc h v c.pc]
    exact (RecordChange.ARM64.frame_slots a.saved a.stack 1).trans
      (back.trans (RecordChange.ARM64.frame_slots c.saved c.stack 1).symm))
  have ip : v.pc = t.pc := by rw [a.pc,c.pc,pc]
  have top : t.sp = v.sp := by rw [a.stack,c.stack,stack]
  unfold tailEvents
  rw [finishEq]
  cases h with
  | message => rw [block_public l .afterMessage s.pc a.pc ip top trivial trivial trivial]
  | whoareyou => rw [block_public l .afterChallenge s.pc a.pc ip top trivial trivial trivial]
  | handshake => rfl

end Discv5.OnDatagram.ARM64
