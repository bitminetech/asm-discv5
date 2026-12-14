import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerFetch
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserSchedule

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 6800000

inductive CallerNative (binary : Binary) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : CallerNative binary base s [] s
  | step {s out : CPU} {op : Crypto.AES128CTR.RISCV64.Op} {tail : List (List Access)}
      (decoded : binary.decode ((s.pc - base).toNat) = some op)
      (aligned : s.pc.toNat % 2 = 0)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (later : CallerNative binary base (op.step s) tail out) :
      CallerNative binary base s (op.accesses s :: tail) out

inductive CallerScheduled (binary : Binary) (base : Addr) {P : Addr → Prop}
    (schedule : MemorySchedule P) : Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : CallerScheduled binary base schedule tick s [] s
  | step {tick : Nat} {s out : CPU} {op : Crypto.AES128CTR.RISCV64.Op} {tail : List (List Access)}
      (decoded : binary.decode ((s.pc - base).toNat) = some op)
      (aligned : s.pc.toNat % 2 = 0)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (later : CallerScheduled binary base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) tail out) :
      CallerScheduled binary base schedule tick s ((op.accesses (s.write (schedule.advance tick s))) :: tail) out

theorem CallerNative.scheduled {binary : Binary} {base : Addr} {s t out : CPU}
    {events : List (List Access)} (native : CallerNative binary base s events out)
    {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (agreement : BorrowAgreement P s t) (within : ∀ event ∈ events, ∀ a ∈ event, a.Within P) :
    ∃ result, CallerScheduled binary base schedule tick t events result ∧ BorrowAgreement P out result := by
  induction native generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s out op tail decoded aligned grants later ih =>
    let advanced := t.write (schedule.advance tick t)
    have before : BorrowAgreement P s advanced :=
      agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have accesses := op.accesses_agree before
    have protectedAccess (a : Access) (hit : a ∈ op.accesses s) : a.Within P :=
      within _ List.mem_cons_self a hit
    have allowed : (op.accesses advanced).all (Access.permitted advanced.mem) = true := by
      rw [← accesses]
      apply List.all_eq_true.mpr
      intro a hit
      rw [← a.permitted_agrees s.mem advanced.mem P before.memory (protectedAccess a hit)]
      exact List.all_eq_true.mp grants a hit
    have pc : s.pc = t.pc := agreement.pc
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees before protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [accesses]
    exact ⟨result, .step (by simpa only [← pc] using decoded)
      (by simpa only [← pc] using aligned) allowed remaining, final⟩

private def physicalOnly : MemorySchedule (fun _ => True) where
  advance _ s := s.mem
  preserves _ _ _ _ := rfl

private theorem CallerNative.physicalOnly {binary : Binary} {base : Addr} {s out : CPU}
    {events : List (List Access)} (path : CallerNative binary base s events out) (tick : Nat) :
    CallerScheduled binary base physicalOnly tick s events out := by
  induction path generalizing tick with
  | nil => exact .nil tick _
  | step decoded aligned grants tail ih =>
    exact .step decoded aligned grants (ih (tick + 1))

/-- A schedule of local caller instructions retires from the resident
runner or node bytes through the actual Sail semantics in User mode. -/
theorem CallerScheduled.physical {binary : Binary} {P : Addr → Prop} {schedule : MemorySchedule P}
    {base : Addr} {tick : Nat} {s out initial : CPU} {events : List (List Access)}
    (path : CallerScheduled binary base schedule tick s events out)
    (code : binary.loaded base s)
    (protectedCode : ∀ i < byteLength binary.chunks, P (base + BitVec.ofNat 64 i))
    (codeReadOnly : ∀ i < byteLength binary.chunks,
      s.mem.canWrite (base + BitVec.ofNat 64 i) 1 = false)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (executable : ∀ pc op, binary.decode (pc - base).toNat = some op → initial.mem.canExec pc 4 = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, ObservedPath layout ordinary initial m peers asts final events ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial out := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | @step tick s out op tail decoded aligned grants later ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let mem := schedule.advance tick s
      let c := s.write mem
      let resumed := applyPeer m peer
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
      have cCode : binary.loaded base c := by
        intro i inside
        have cell := schedule.preserves tick s _ (protectedCode i inside)
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (code i inside)
      have cReadOnly (i : Nat) (inside : i < byteLength binary.chunks) :
          c.mem.canWrite (base + BitVec.ofNat 64 i) 1 = false := by
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm]
        rw [← scheduleRights tick s]
        exact codeReadOnly i inside
      have exec : c.mem.canExec c.pc 4 = true :=
        (ctr_same_exec cRights _ _).trans (executable s.pc op decoded)
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, next, ran, width, decodedAst, nextState, nextSystem, nextFrame, effects⟩ :=
        Binary.retire updated (platform.native resumed (system.trans stable))
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) cCode decoded aligned exec
          (fun access member => List.all_eq_true.mp grants access member)
      have ordinaryWrites := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      have nextCode : binary.loaded base (op.step c) := by
        intro i inside
        have cell := op.protected_cell c (base + BitVec.ofNat 64 i) grants
          (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using cReadOnly i inside)
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (cCode i inside)
      have nextReadOnly (i : Nat) (inside : i < byteLength binary.chunks) :
          (op.step c).mem.canWrite (base + BitVec.ofNat 64 i) 1 = false := by
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm]
        rw [op.permissions]
        exact cReadOnly i inside
      have remainingTicks : remaining.length = tail.length := by simpa using ticks
      obtain ⟨final, asts, run, agreement, endSystem, endFrame, endRights⟩ :=
        ih nextCode nextReadOnly nextState ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryWrites) remaining remainingTicks
      exact ⟨final, ast :: asts, .cons updated ran width decodedAst cRights grants nextState nextFrame effects run, agreement,
        (stable.trans nextSystem).trans endSystem, (kept.trans ordinaryWrites).trans endFrame, endRights⟩

theorem CallerNative.retire_with_peers {binary : Binary} {base : Addr} {s out initial : CPU}
    {events : List (List Access)} (path : CallerNative binary base s events out)
    (code : binary.loaded base s)
    (readOnly : ∀ i < byteLength binary.chunks, s.mem.canWrite (base + BitVec.ofNat 64 i) 1 = false)
    (executable : ∀ pc op, binary.decode (pc - base).toNat = some op → initial.mem.canExec pc 4 = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, ObservedPath layout ordinary initial m peers asts final events ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial out :=
  (path.physicalOnly 0).physical code (fun _ _ => True.intro) readOnly
    (fun _ _ _ => rfl) executable (fun _ _ => True.intro) platform view system rights metadata peers ticks

end Discv5.SendWhoareyou.RISCV64
