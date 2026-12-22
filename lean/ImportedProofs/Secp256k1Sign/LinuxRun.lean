import ImportedProofs.Discv5ReseedRISCV64.WholeEffects
import ImportedProofs.Secp256k1Sign.LinuxLinked
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.IDSign.RISCV64.Linux

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)

variable {I : Type} {images : Images I}

private theorem code_live {s t : CPU} {P : Addr → Prop}
    (code : Loaded images s.mem) (agrees : BorrowAgreement P s t)
    (within : ∀ r i, i < byteLength (images.bytes r) →
      P (images.address r + BitVec.ofNat 64 i)) : Loaded images t.mem where
  bytes r i hi := (congrArg UInt8.ofBitVec (read8_of_cell _
    (agrees.memory _ (within r i hi))).symm).trans (code.bytes r i hi)
  readOnly r i hi := by
    have before := code.readOnly r i hi
    dsimp only at before ⊢
    unfold Arm64.Memory.perm at before ⊢
    rw [← agrees.memory _ (within r i hi)]
    exact before

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- Replay a scheduled linked segment with physical peer writes. Each
    instruction receives one scheduler tick and one real Sail retirement. -/
theorem Checked.run {P : Addr → Prop} {s out initial : CPU}
    {events : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine} {tick : Nat} {schedule : MemorySchedule P}
    (cert : Checked images) (run : Crypto.RISCV64.Linked.Scheduled images schedule tick s events out)
    (code : Loaded images s.mem)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (codeWithin : ∀ r i, i < byteLength (images.bytes r) →
      P (images.address r + BitVec.ofNat 64 i))
    (aligned : ∀ r, (images.address r).toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (images.address r) (byteLength (images.bytes r) + 2) = true)
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, UserPeerTrace layout ordinary m peers events asts final ∧ NativeEffects m final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission initial out := by
  induction run generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, .refl _, view, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | @step tick s t r op events fetched permit tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := s.write (schedule.advance tick s)
      let resumed := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have updated : VirtualState layout resumed c := by
        refine ⟨⟨projected.regs.pc, projected.regs.gprs⟩, ?_⟩
        intro a observed
        exact (projected.ram a observed).trans
          (read8_of_cell a (schedule.preserves tick s a (seen a observed)))
      have agrees : BorrowAgreement P s c := ⟨rfl,rfl,schedule.preserves tick s⟩
      have liveCode := code_live code agrees codeWithin
      have cRights : SamePermission initial c := fun p => (rights p).trans (scheduleRights tick s p)
      have imageExec : c.mem.canExec (images.address r) (byteLength (images.bytes r) + 2) = true :=
        (allPerm_eq_of_perm (fun p => (cRights p).symm) (·.x) _ _).trans (executable r)
      obtain ⟨even, fetchExec⟩ := cert.window fetched (aligned r) imageExec
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      have liveProfile := platform.native resumed (system.trans stable)
      obtain ⟨ast, next, ran, projectedOp, nextView, nextSystem, nextFrame, effects⟩ :=
        cert.step liveCode updated liveProfile
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) fetched even fetchExec permit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      obtain ⟨final,asts,executed,rest,after,finalSystem,finalFrame,finalRights⟩ :=
        ih (liveCode.after_step permit) nextView ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryFrame) remaining (by simpa using ticks)
      exact ⟨final, ast :: asts, .cons c op updated liveProfile fetch even fetchExec (data _)
        projectedOp ran nextView nextFrame effects executed,
        ((applyPeer_effects m peer).trans effects).trans rest, after, (stable.trans nextSystem).trans finalSystem,
        (kept.trans ordinaryFrame).trans finalFrame, finalRights⟩

end Discv5.IDSign.RISCV64.Linux
