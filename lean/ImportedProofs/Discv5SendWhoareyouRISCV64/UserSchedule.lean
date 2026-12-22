import ImportedProofs.Discv5SendWhoareyouRISCV64.Observed
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserFetch
import ImportedProofs.Discv5ReseedRISCV64.Peer
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.Poly1305.RISCV64SailReplay

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrScheduledRun codeBytes)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 6800000

private theorem ctr_fetch_member (op : Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core inner => exact Crypto.Poly1305.RISCV64.sail_head_fetch inner s
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative =>
    simp [Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.width]

theorem ctr_same_exec {initial current : CPU} (h : SamePermission initial current)
    (addr : Addr) (bytes : Nat) :
    current.mem.canExec addr bytes = initial.mem.canExec addr bytes := by
  induction bytes generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm]
    rw [← h addr]
    congr 1
    exact ih _

/-- Real User-mode retirements of a CTR schedule, with one exterior physical
RAM opportunity per instruction. The abstract schedule may change exterior
bytes but inherits the admitted virtual permissions and preserves the entire
observed virtual view. The translation is supplied by the Linux platform. -/
theorem ctr_schedule_in_user_mode {P : Addr → Prop} {schedule : MemorySchedule P}
    {base : Addr} {tick : Nat} {s out initial : CPU} {events : List (List Access)}
    (path : CtrScheduledRun base schedule tick s events out)
    (code : CtrCodeLoaded base s.mem)
    (protectedCode : ∀ p, codeBytes base p → P p)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (executable : ∀ r : CtrRoutine, ∀ pc op,
      r.decode (pc - r.address base).toNat = some op → initial.mem.canExec pc 4 = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, ObservedPath layout ordinary initial m peers asts final events ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission initial out := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _, .refl _, rights⟩
    | cons => simp at ticks
  | @step tick s out r op tail fetched grants later ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := s.write (schedule.advance tick s)
      let resumed := applyPeer m peer
      have peerEffects : NativeEffects m resumed := by
        unfold resumed
        cases peer <;> exact ⟨rfl,rfl,rfl,rfl⟩
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have updated : VirtualState layout resumed c := by
        refine ⟨⟨projected.regs.pc, projected.regs.gprs⟩, ?_⟩
        intro a observed
        exact (projected.ram a observed).trans
          (read8_of_cell a (schedule.preserves tick s a (seen a observed)))
      have cRights : SamePermission initial c :=
        fun p => (rights p).trans (scheduleRights tick s p)
      have cCode : CtrCodeLoaded base c.mem := by
        refine ⟨?_, ?_⟩
        · intro rt j hj
          have cell := schedule.preserves tick s _
            (protectedCode _ ⟨rt, j, by omega, rfl⟩)
          exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (code.bytes rt j hj)
        · intro rt j hj
          rw [← cRights, rights]
          exact code.readOnly rt j hj
      let offset := (c.pc - r.address base).toNat
      have atPC : c.pc = r.address base + BitVec.ofNat 64 offset :=
        (address_reconstruct _ _).symm
      obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
      have parse : r.decode offset = some op := by
        have same := Option.some.inj ((r.fetch_loaded cCode atPC (c.pc - r.address base).isLt parsed).symm.trans fetched)
        simpa only [← same] using parsed
      have aligned : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (ctr_fetch_member op c))).1
      have exec : c.mem.canExec c.pc 4 = true :=
        (ctr_same_exec cRights _ _).trans (executable r c.pc op parse)
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, next, ran, width, decodedAst, nextState, nextSystem, nextFrame, effects⟩ :=
        ctr_fetched_in_user_mode updated (platform.native resumed (system.trans stable))
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) cCode parse aligned exec grants
      have ordinaryWrites := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      have remainingTicks : remaining.length = tail.length := by simpa using ticks
      obtain ⟨final, asts, run, agreement, endSystem, endFrame, endEffects, endRights⟩ :=
        ih (cCode.after_step grants) nextState ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryWrites) remaining remainingTicks
      exact ⟨final, ast :: asts, .cons updated ran width decodedAst cRights grants nextState nextFrame effects run, agreement,
        (stable.trans nextSystem).trans endSystem, (kept.trans ordinaryWrites).trans endFrame,
        (peerEffects.trans effects).trans endEffects, endRights⟩

end Discv5.SendWhoareyou.RISCV64
