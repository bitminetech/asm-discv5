import ImportedProofs.Secp256k1Sign.InitExpandRISCV64

import ImportedProofs.Secp256k1Sign.InitUserReplayRISCV64

namespace Discv5.Init.RISCV64.Expand

open Discv5.Imported
open Crypto.Secp256k1.Decompress.RISCV64
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (read8_of_cell)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (AccessEvent CallAccess EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)

private theorem no_prior_return_fetch {s t out : CPU} {events : List (List Access)} (h : CallableEntry s)
    (path : Replay (imagesAt s.pc) t events out) :
    ∀ steps ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ steps := by
  induction path with
  | nil => simp
  | @step before after r op rest fetched _ _ ih =>
    intro steps member width continuation
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨pc, _⟩ := only_fetch continuation
      rw [h.outLink r before pc.symm] at fetched
      contradiction
    · exact ih steps later width continuation


private def idle (p : BorrowScope) : MemorySchedule p.protected where
  advance := fun _ cpu => cpu.mem
  preserves := fun _ _ _ _ => rfl

set_option maxRecDepth 36000
set_option maxHeartbeats 4900000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m n : RegisterMachine} {s t u : CPU} {d : Fn} {p : BorrowScope}
    {events : List (List Access)} {ticks : List (Option (PeerWrite layout ordinary))}

structure Live (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (m : RegisterMachine) (s : CPU) (p : BorrowScope) : Prop where
  grants : ScopedPermissions p s.mem
  included : ∀ q, (borrowScope s.pc s).protected q → p.protected q
  observed : ∀ q, layout.observed q → p.protected q
  platform : PeerPlatform layout ordinary m s
  view : VirtualState layout m s

structure Native (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (m : RegisterMachine) (s : CPU) (d : Fn) (p : BorrowScope)
    (ticks : List (Option (PeerWrite layout ordinary))) (events : List (List Access))
    (n : RegisterMachine) (t : CPU) : Prop extends Post s t d where
  trace : ∃ asts, UserPeerTrace layout ordinary m ticks events asts n
  view : VirtualState layout n t
  system : SystemRegistersAgree m n
  ram : RAMFrame ordinary m n
  rights : SamePermission s t
  frame : ∀ q, p.protected q → ¬ (stackBuffer s).Contains q → ¬ (outputBuffer s).Contains q →
    t.mem.cells q = s.mem.cells q
  first : ∀ group ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ group
  loan : ∀ group ∈ events, ∀ a ∈ group, ∀ b ∈ nativeObservation a, CallAccess p (memoryEvent b)
  bound : events.length ≤ stepBound

theorem Post.agree (h : Post s t d) (same : BorrowAgreement p.protected t u)
    (dst : ∀ q, (outputBuffer s).Contains q → p.protected q)
    (valid : (outputBuffer s).Valid) : Post s u d := by
  have reg (r) : u.reg r = t.reg r := by simp only [CPU.reg,same.registers]
  refine ⟨same.pc.symm.trans h.pc, (reg _).trans h.sp, fun i => (reg _).trans (h.registers i),
    fun r ok => (reg r).trans (h.platform r ok), (reg _).trans h.ok, Eq.trans ?_ h.bytes⟩
  apply List.ext_getElem
  · simp [octets]
  · intro i fit _
    have inside : i < 64 := by simpa [octets] using fit
    have observed := dst _ (Crypto.ARM64.Imported.caller_region_contains_offset _ valid i inside)
    have kept : t.mem.read8 (s.reg 11 + BitVec.ofNat 64 i) =
        u.mem.read8 (s.reg 11 + BitVec.ofNat 64 i) := read8_of_cell _ (same.memory _ observed)
    simp [octets]
    exact kept.symm

theorem Return.native (h : Return s t d events) (entry : Input s d)
    (live : Live layout ordinary m s p) (length : ticks.length = events.length) :
    ∃ n u, Native layout ordinary m s d p ticks events n u ∧ VirtualState layout n t := by
  have code := entry.entry.invocation
  have within (r : Image) (i : Nat) (hi : i < byteLength ((imagesAt s.pc).bytes r)) :
      p.protected ((imagesAt s.pc).address r + BitVec.ofNat 64 i) :=
    live.included _ (.inl (.inl ⟨r,Crypto.ARM64.Imported.caller_region_contains_offset _
      (entry.entry.codeExtent r) i (by change i < byteLength ((imagesAt s.pc).bytes r) + 2; omega)⟩))
  have access := h.access p live.grants
  obtain ⟨out, final, asts, traced, result, same, systems, frame, perm⟩ :=
    replay_in_user_mode (user_certificates _) h.run code.code (idle p) (fun _ _ _ => rfl) within
      (fun group member a included => within_scope (access group member a included)) (family_address_even _ code.aligned)
      entry.entry.fetch live.observed live.platform live.view (BorrowAgreement.refl _ _)
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) 0 ticks length
  have post := h.toPost.agree (p := p) same
    (fun q hit => live.included q (.inr (.inr hit))) code.output.extent
  refine ⟨final,out,⟨post,⟨asts,traced⟩,result,systems,frame,perm,
    fun q held a b => (same.memory q held).symm.trans (h.frame q a b),
    no_prior_return_fetch entry.entry h.run,traced.native_loan live.observed access,h.bound⟩,⟨⟨?_,?_⟩,?_⟩⟩
  · rw [same.pc];exact result.regs.pc
  · intro r
    rw [result.regs.gprs]
    simp only [CPU.reg,same.registers]
  · intro q hq
    rw [result.ram q hq,read8_of_cell q (same.memory q (live.observed q hq))]

end Discv5.Init.RISCV64.Expand
