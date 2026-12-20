import ImportedProofs.Secp256k1Sign.RecordSignSerialARM64

namespace Discv5.RecordBuild.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope)
open Discv5.IDSign.ARM64 (Nested PublicAddresses Scheduled Loan)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes Agrees writes publish)
open Crypto.ARM64.Imported (BorrowEnvironment)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference signature Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {x y : Input} {a b : Vector UInt8 32} {c d : Nested fast os base}


open Arm64 (State Memory)
open Crypto.ARM64.Imported
variable {scope : BorrowScope}

theorem schedule_readable (h : Loan c scope) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (actual : State) (cpu : CPUProjection c.cpu = CPUProjection actual)
    (cells : SameCellsOn scope.protected c.cpu.mem actual.mem)
    {events serial} (path : SignPath fast os base c.authority c.fpcr c.cpu events serial)
    (cert : Crypto.Secp256k1.Sign.ARM64.SignResult c.cpu serial) (rights : OutputRights c.cpu serial) :
    ∃ out, Scheduled c env tick actual events out ∧ OutputRights c.cpu out := by
  obtain ⟨out,run,⟨regs,final⟩,_,safe⟩ :=
    path.interleave h.text h.grants env tick actual cpu cells
  have post := c.invocation.publish_result cert path.system_frame regs
    (fun p hp => final p (h.held p hp))
  refine ⟨out,⟨run,post,?_,path.bounded,safe⟩,?_⟩
  · intro p hp off
    apply (final p hp).symm.trans
    exact cert.outside _ (fun hit => off (.inl ((c.invocation.stack_bound.2.2 p).mp hit)))
      (caller_outside_delta _ post.capacity.1 p (fun hit => off (.inr hit)))
  intro j fit
  let q := c.cpu.readReg64 .x2 + BitVec.ofNat 64 j
  have eq : out.mem.cells q = serial.mem.cells q :=
    (final q (h.held q (.inr (.inr (caller_region_contains_offset _ post.capacity.1 j fit))))).symm
  have same : CellsOnRange out.mem serial.mem q 1 := by
    intro k hk
    rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact eq
  obtain ⟨perm,read⟩ := rights j fit
  refine ⟨Eq.trans ?_ perm,fun ok => (canRead_cells_eq _ _ q 1 same).trans (read ok)⟩
  change out.mem.perm q = serial.mem.perm q
  unfold Memory.perm
  rw [eq]

theorem sign_pair_readable {one two : BorrowScope} (p : Prepared c x a) (q : Prepared d y b)
    (l : Loan c one) (r : Loan d two) (k j : Nat)
    (left : BorrowEnvironment one (fun _ => True)) (right : BorrowEnvironment two (fun _ => True))
    {first second : Arm64.State}
    (oneCPU : Crypto.ARM64.Imported.CPUProjection c.cpu = Crypto.ARM64.Imported.CPUProjection first)
    (oneCells : Crypto.ARM64.Imported.SameCellsOn one.protected c.cpu.mem first.mem)
    (twoCPU : Crypto.ARM64.Imported.CPUProjection d.cpu = Crypto.ARM64.Imported.CPUProjection second)
    (twoCells : Crypto.ARM64.Imported.SameCellsOn two.protected d.cpu.mem second.mem)
    (addresses : PublicAddresses c d) (release : (reference x a).1 = (reference y b).1) :
    ∃ u v events, Scheduled c left k first events u ∧ Scheduled d right j second events v ∧
      OutputRights c.cpu u ∧ OutputRights d.cpu v ∧
      u.readReg64 .x0 = v.readReg64 .x0 := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact Ready.public p q release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,addresses.link,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂,lo,ro⟩ := serial_pair c.invocation d.invocation c.fpcr d.fpcr same
  obtain ⟨u,h,lok⟩ := schedule_readable l left k first oneCPU oneCells p₁ h₁ lo
  obtain ⟨v,i,rok⟩ := schedule_readable r right j second twoCPU twoCells p₂ h₂ ro
  have post := h.2.1
  have post' := i.2.1
  refine ⟨u,v,events,h,i,lok,rok,?_⟩
  rw [post.status,post'.status,eq]

end Discv5.RecordBuild.ARM64
