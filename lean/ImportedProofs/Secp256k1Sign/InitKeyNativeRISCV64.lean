import ImportedProofs.Secp256k1Sign.InitKeyCertificatesRISCV64
import ImportedProofs.Secp256k1Sign.InitUserReplayRISCV64
import ImportedProofs.Secp256k1Sign.InitKeyPairRISCV64

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64 (CPU Reg Addr Access memoryEvent BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (BorrowScope CallAccess AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope frameSlot)
open Crypto.Secp256k1.PublicKey.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

def fullStack (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2 - 1392,1392⟩
def outputArea (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 11,33⟩

structure CallIn (base : Addr) (policy : CPU → BorrowScope) where
  cpu : CPU
  body : Invocation base cpu
  aligned : base.toNat % 2 = 0
  fetch : ∀ r, cpu.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true
  outside : ∀ r (u : CPU), u.pc = cpu.reg 1 → (imagesAt base).fetch r u = none
  machine : RegisterMachine
  layout : TranslatedMemory
  ordinary : Addr → Prop
  platform : PeerPlatform layout ordinary machine cpu
  view : VirtualState layout machine cpu
  separate : ∀ p, (scope base cpu).shared p → ¬ (scope base cpu).exclusive p
  grants : ScopedPermissions (policy cpu) cpu.mem
  observed : ∀ p, layout.observed p → (policy cpu).protected p
  included : ∀ p, (scope base cpu).protected p → (policy cpu).protected p

variable {policy : CPU → BorrowScope} {base : Addr}

structure Environment (c : CallIn base policy) where
  peer : Nat → Option (PeerWrite c.layout c.ordinary)
  event : Nat → (CPU × RegisterMachine) → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (policy c.cpu) (event tick state)

structure PublicEntry (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  key : s.reg 10 = t.reg 10
  output : s.reg 11 = t.reg 11
  returnAddress : s.reg 1 = t.reg 1

def Owned (p : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ group ∈ events, ∀ a ∈ group, ∀ b ∈ nativeObservation a, CallAccess p (memoryEvent b)

structure NativeSchedule (c : CallIn base policy) (env : Environment c)
    (events : List (List Access)) (out : CPU × RegisterMachine) : Prop where
  retirements : ∃ asts, UserPeerTrace c.layout c.ordinary c.machine
    (List.ofFn (fun i : Fin events.length => env.peer i.val)) events asts out.2
  first : ∀ group ∈ events, ∀ n, Access.fetch (c.cpu.reg 1) n ∉ group
  returned : out.1.pc = c.cpu.reg 1

structure NativeResult (c : CallIn base policy) (out : CPU × RegisterMachine) : Prop where
  sp : out.1.reg 2 = c.cpu.reg 2
  saved : ∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.1.reg r = c.cpu.reg r
  frame : ∀ p, ¬ (fullStack c.cpu).Contains p → ¬ (outputArea c.cpu).Contains p →
    out.1.mem.cells p = c.cpu.mem.cells p
  state : VirtualState c.layout out.2 out.1
  system : SystemRegistersAgree c.machine out.2
  metadata : RAMFrame c.ordinary c.machine out.2
  permissions : SamePermission c.cpu out.1

private theorem before_return (c : CallIn base policy) {s t : CPU} {events}
    (run : Replay (imagesAt base) s events t) :
    ∀ group ∈ events, ∀ n, Access.fetch (c.cpu.reg 1) n ∉ group := by
  induction run with
  | nil => simp
  | @step u v r op rest fetched _ _ ih =>
    intro group member n seen
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨pc,_⟩ := only_fetch seen
      rw [c.outside r u pc.symm] at fetched
      contradiction
    · exact ih group later n seen

private theorem permissions {s t : CPU} {events} (run : Replay (imagesAt base) s events t) :
    SamePermission s t := by
  induction run with
  | nil => exact fun _ => rfl
  | @step u v r op rest _ _ _ ih => exact fun p => (op.permissions u p).symm.trans (ih p)

private def idle (p : BorrowScope) : MemorySchedule p.protected where
  advance := fun _ cpu => cpu.mem
  preserves := fun _ _ _ _ => rfl

theorem CallIn.native (c : CallIn base policy) (env : Environment c) {out : CPU} {events}
    (run : Replay (imagesAt base) c.cpu events out)
    (pc : out.pc = c.cpu.reg 1) (sp : out.reg 2 = c.cpu.reg 2)
    (saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register)
    (frame : ∀ p, ¬ (fullStack c.cpu).Contains p → ¬ (outputArea c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :
    ∃ n, NativeSchedule c env events (out,n) ∧ NativeResult c (out,n) ∧ Owned (policy c.cpu) events := by
  have access := run.borrowed_accesses c.grants
  have within (r : Image) (i : Nat) (hi : i < byteLength ((imagesAt base).bytes r)) :
      (policy c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 i) :=
    c.included _ (.inl (.inr (.inr ⟨r,caller_region_contains_offset _ (c.body.codeExtent r) i
      (by change i < byteLength ((imagesAt base).bytes r) + 2; omega)⟩)))
  let ticks := List.ofFn (fun i : Fin events.length => env.peer i.val)
  obtain ⟨u,n,asts,path,view,same,sys,ram,_⟩ :=
    Expand.replay_in_user_mode (user_certificates base) run c.body.loaded (idle (policy c.cpu))
      (fun _ _ _ => rfl) within (fun group member a seen => within_scope (access group member a seen))
      (family_address_even _ c.aligned) c.fetch c.observed c.platform c.view (BorrowAgreement.refl _ _)
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) 0 ticks (by simp [ticks])
  refine ⟨n,⟨⟨asts,path⟩,before_return c run,pc⟩,⟨sp,saved,keeps_platform run c.body.loaded,frame,
    ⟨⟨?_,?_⟩,?_⟩,sys,ram,permissions run⟩,path.native_loan c.observed access⟩
  · rw [same.pc]
    exact view.regs.pc
  · intro r
    rw [view.regs.gprs]
    simp only [CPU.reg,same.registers]
  · intro q h
    rw [view.ram q h,read8_of_cell q (same.memory q (c.observed q h))]

end Discv5.Init.RISCV64.KeyCall
