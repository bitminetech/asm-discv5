import ImportedProofs.Discv5PacketEncode.LinuxSeal.UserFetch
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Serial
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.AES128GCMAE.RISCV64 (instructions Code)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 100000 in
theorem seal_serial_in_user_mode {base : Addr} {P : Addr → Prop} {s out initial t : CPU}
    {events : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine} (run : Serial base s events out)
    (schedule : MemorySchedule P) (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (codeWithin : ∀ i < byteLength instructions, P (base + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ events, ∀ a ∈ group, a.Within P)
    (baseAligned : base.toNat % 2 = 0)
    (executable : initial.mem.canExec base (byteLength instructions + 2) = true)
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement P s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m) (tick : Nat)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ actual final asts, PeerLocalPath layout ordinary m peers asts final ∧
      VirtualState layout final actual ∧ BorrowAgreement P out actual ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission initial actual := by
  induction run generalizing m t tick peers with
  | nil =>
    cases peers with
    | nil => exact ⟨t, m, [], .nil _, view, agree, fun _ _ => rfl, RAMFrame.refl _ _, .refl _, rights⟩
    | cons => simp at ticks
  | @step s out op off tail decoded pc code _ grants rest ih =>
    obtain ⟨even,fits,permit⟩ := grants
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := t.write (schedule.advance tick t)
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
          (read8_of_cell a (schedule.preserves tick t a (seen a observed)))
      have agrees : BorrowAgreement P s c := agree.trans ⟨rfl, rfl, schedule.preserves tick t⟩
      have access := op.accesses_agree agrees
      have inside : ∀ a ∈ op.accesses s, a.Within P := borrowed _ List.mem_cons_self
      have livePermit : (op.accesses c).all (Access.permitted c.mem) = true := by
        rw [← access]
        apply List.all_eq_true.mpr
        intro a member
        rw [← a.permitted_agrees s.mem c.mem P agrees.memory (inside a member)]
        exact List.all_eq_true.mp permit _ member
      have liveCode : Code base c := by
        intro i within
        exact (congrArg UInt8.ofBitVec
          (read8_of_cell _ (agrees.memory _ (codeWithin i within)).symm)).trans (code i within)
      have atPC : c.pc = base + BitVec.ofNat 64 off := agrees.pc.symm.trans pc
      have aligned : c.pc.toNat % 2 = 0 := by
        rw [atPC, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have cRights : SamePermission initial c :=
        fun p => (rights p).trans (scheduleRights tick t p)
      have imageExec : c.mem.canExec base (byteLength instructions + 2) = true :=
        (allPerm_eq_of_perm (fun p => (cRights p).symm) (·.x) base _).trans executable
      have minimum : 2 ≤ op.width := by
        have packed := decoded.size
        have member : decoded.bytes ∈ instructions := (congrArg (decoded.bytes ∈ ·) decoded.partition).mpr
          (List.mem_append_right _ List.mem_cons_self)
        have all : instructions.all (fun b => decide (2 ≤ b.size)) = true := by decide +kernel
        exact packed ▸ of_decide_eq_true (List.all_eq_true.mp all _ member)
      have fetchExec : c.mem.canExec c.pc 4 = true := by
        apply (allPerm_true_iff _ _ _ _).mpr
        intro j within
        rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (allPerm_true_iff _ _ _ _).mp imageExec (off + j) (by omega)
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, next, ran, _, nextView, nextSystem, nextFrame, effects⟩ :=
        seal_fetched_in_user_mode updated (platform.native resumed (system.trans stable))
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) liveCode atPC decoded aligned fetchExec livePermit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      obtain ⟨actual, final, asts, executed, after, finalAgree, finalSystem, finalFrame, finalEffects, finalRights⟩ :=
        ih (fun e h => borrowed e (List.mem_cons_of_mem _ h)) nextView
          (op.step_agrees agrees inside) ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryFrame) (tick + 1) remaining (by simpa using ticks)
      exact ⟨actual, final, ast :: asts, .cons ran nextFrame executed, after, finalAgree,
        (stable.trans nextSystem).trans finalSystem, (kept.trans ordinaryFrame).trans finalFrame,
        (peerEffects.trans effects).trans finalEffects, finalRights⟩

end Discv5.PacketSeal.RISCV64
