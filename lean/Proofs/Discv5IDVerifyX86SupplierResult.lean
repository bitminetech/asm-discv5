import Proofs.Discv5IDVerifyX86SupplierEntry

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1.Verify (ClearRange Space Within work)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

open Crypto.HMACSHA256.X86_64 (platformSame)
open Discv5.IDSign.X86_64 (linked_pc)
open Crypto.X86_64.Linked (LinkedReplay)

abbrev acceptedBound := stepBound

def value (s : Cpu) := Supplier.result (expected s)

structure NativeResult (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState s
  status : out.regs.get .rax = BitVec.ofNat 64 (value s).status
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (output s).Contains p →
    out.mem.read p = s.mem.read p
  result : match value s with
    | .invalidKey => ∀ p, (output s).Contains p → out.mem.read p = s.mem.read p
    | .checked valid => out.mem.readSize .q (s.regs.get .rcx) = if valid then 1#64 else 0#64


variable {s t : Cpu} {a : Authority} {events : List Event}

theorem Access.before_return (h : Access s a) (path : Replay s.rip a s events t) :
    ∀ e ∈ events, e.1 ≠ returnPC s := by
  suffices ∀ u : Cpu, ∀ {xs : List Event}, Replay s.rip a u xs t →
      ∀ e ∈ xs, e.1 ≠ returnPC s from this s path
  intro u xs run
  clear path
  induction run with
  | nil => simp
  | @step u _ r _ _ _ _ found _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · intro eq
      obtain ⟨i,fit,pc⟩ := Discv5.IDSign.X86_64.linked_fetch_pc found
      apply h.outsideLink
      rw [← eq]
      exact pc.symm ▸ h.code_inside r i fit
    · exact ih _ later

theorem Entry.native (h : Entry s a) (path : VerifyPath s.rip a s events t)
    (rights : ScopedAuthority (scope s) a) : NativeResult s t := by
  have run := replay path
  have post : Published s.rip s t := h.invocation.publish_result path.result
    (platformSame run.keeps_platform) (m := t.mem) (KeepsBorrowed.refl _ _)
  refine ⟨post.pc,post.stack,post.saved,post.live,run.keeps_platform,?_,?_,?_⟩
  · rw [post.status,value]
    cases expected s <;> rfl
  · intro p _ away slot
    exact run.keeps_unwritable p (fun w => (rights.write p w).elim away slot)
  · unfold value
    cases eq : expected s with
    | none =>
      intro p hit
      have delta : (p - s.regs.get .rcx).toNat < 8 := by
        simp only [output,resultBuffer,Region.Contains] at hit
        bv_omega
      have cell := post.unchanged eq ⟨_,delta⟩
      change (byteView t.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 (p - s.regs.get .rcx).toNat) =
        (byteView s.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 (p - s.regs.get .rcx).toNat) at cell
      rw [Crypto.ARM64.Imported.address_reconstruct] at cell
      simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using cell
    | some b =>
      change t.mem.readSize .q (s.regs.get .rcx) = _
      rw [byteView_read64,post.result b eq]
      cases b <;> rfl

theorem Entry.serial (h : Entry s a) (rights : ScopedAuthority (scope s) a) :
    ∃ out events, Replay s.rip a s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) := by
  obtain ⟨u,_,ev,path,_⟩ := h.invocation.paired h.invocation (by constructor <;> rfl)
  exact ⟨u,ev,replay path,h.native path rights,path.bounded.2,h.before_return (replay path)⟩

end Discv5.IDVerify.Supplier.X86_64
