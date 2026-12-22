import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserFetch
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 300000
set_option maxHeartbeats 9500000

private theorem ghash_step_exec {base : Addr} {s : CPU} {op : GhashOp}
    (code : loaded base s) (fetched : fetch base s = some op)
    (imageExec : s.mem.canExec base (byteLength AES128GHASH.RV64.imageBytes + 2) = true) :
    s.mem.canExec s.pc 4 = true := by
  obtain ⟨off, pc, ⟨site⟩⟩ := fetch_site code fetched
  have split := congrArg byteLength site.partition
  have atOffset : off = byteLength site.before := by simpa using site.address
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append,
    Array.length_toList] at split
  have fits : off + op.width ≤ byteLength AES128GHASH.RV64.imageBytes := by
    change byteLength AES128GHASH.RV64.imageBytes = byteLength site.before + (site.bytes.size + byteLength site.after) at split
    rw [atOffset, ← site.size, split]
    omega
  have member : site.bytes ∈ AES128GHASH.RV64.imageBytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have all : AES128GHASH.RV64.imageBytes.all (fun b => decide (2 ≤ b.size)) = true := by decide +kernel
  have minimum : 2 ≤ op.width := site.size ▸ of_decide_eq_true (List.all_eq_true.mp all _ member)
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j seen
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp imageExec (off + j) (by omega)

theorem ghash_schedule_in_user_mode {P : Addr → Prop} {schedule : MemorySchedule P}
    {base : Addr} {tick : Nat} {s out initial : CPU} {ops : List GhashOp} {events : List (List Access)}
    (path : ScheduledReplay base schedule tick s ops events out)
    (code : loaded base s) (baseAligned : base.toNat % 2 = 0)
    (protectedCode : ∀ i < byteLength AES128GHASH.RV64.imageBytes, P (base + BitVec.ofNat 64 i))
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (executable : initial.mem.canExec base (byteLength AES128GHASH.RV64.imageBytes + 2) = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, PeerLocalPath layout ordinary m peers asts final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission initial out := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _, .refl _, rights⟩
    | cons => simp at ticks
  | @step tick s out op ops tail fetched allowed later ih =>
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
      have cCode : loaded base c := by
        intro j hj
        exact (congrArg UInt8.ofBitVec
          (read8_of_cell _ (schedule.preserves tick s _ (protectedCode j hj)).symm)).trans (code j hj)
      have imageExec : c.mem.canExec base (byteLength AES128GHASH.RV64.imageBytes + 2) = true :=
        (allPerm_eq_of_perm (fun p => (cRights p).symm) (·.x) base _).trans executable
      have exec := ghash_step_exec cCode fetched imageExec
      have aligned : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ (op.fetch_member c))).1
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, next, ran, _, nextState, nextSystem, nextFrame, effects⟩ :=
        ghash_fetched_in_user_mode updated (platform.native resumed (system.trans stable))
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) cCode fetched aligned exec allowed
      have grants : CodeGrants AES128GHASH.RV64.imageBytes base c := by
        refine ⟨baseAligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
        intro j within
        exact (allPerm_true_iff _ _ _ _).mp imageExec j (by omega)
      have ordinaryWrites := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      have remainingTicks : remaining.length = tail.length := by simpa using ticks
      obtain ⟨final, asts, run, agreement, endSystem, endFrame, endEffects, endRights⟩ :=
        ih (code_loaded_after cCode grants allowed) nextState ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryWrites) remaining remainingTicks
      exact ⟨final, ast :: asts, .cons ran nextFrame run, agreement,
        (stable.trans nextSystem).trans endSystem, (kept.trans ordinaryWrites).trans endFrame,
        (peerEffects.trans effects).trans endEffects, endRights⟩

#print axioms ghash_schedule_in_user_mode
end Discv5.MessageDecrypt.RISCV64
