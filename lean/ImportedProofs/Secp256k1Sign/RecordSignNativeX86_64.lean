import ImportedProofs.Secp256k1Sign.RecordResumptionX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {c d : Nested false .linux (base + BitVec.ofInt 64 (targetOffset l .sign))}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.X86_64 (Published borrowScope)
open Discv5.IDSign.X86_64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

open Discv5.IDSign.X86_64 (Loan Scheduled)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

structure AtSigner (l : LinkLayout) (base state : Address) (initial : Cpu) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (s : Cpu)
    (c : Nested false .linux (base + BitVec.ofInt 64 (targetOffset l .sign))) (scope : BorrowScope) : Prop where
  issued : Issued l base state (workPtr initial) x sk m s c
  loan : Loan c scope
  held : Held scope state (workPtr initial) (base + BitVec.ofInt 64 (targetOffset l .sign))
  room : SignSpace state (workPtr initial) 1992
  save : ∀ q, savedAt initial q → scope.protected q
  prior : Saved initial s
  live : s.ms = none
  stack : s.regs.rsp = workPtr initial
  mid : canonical (base + 218) = true
  exit : canonical (base + 327) = true

variable {initial start s' t' : Cpu} {scope' : BorrowScope}
    {left : Crypto.X86_64.Environment scope} {right : Crypto.X86_64.Environment scope'}
    {tick j : Nat} {events : List Event}

structure SignRetired (base state : Address) (initial : Cpu) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (t : Cpu) : Prop where
  resume : Resumption base state x sk m initial t (afterSign t)
  rc : (afterSign t).regs.rax = remap (t.regs.rax)
  live : t.ms = none
  small : t.regs.rax.toNat ≤ 23
  jump : canonical (t.rip + 7) = true

theorem AtSigner.retired (h : AtSigner l base state initial x sk m s c scope)
    (run : Scheduled c left tick events t) :
    SignRetired base state initial x sk m t := by
  have post := run.2.1
  have back := h.issued.retire post run.2.2.1 h.held h.room h.save h.mid h.exit h.prior h.live h.stack
  have writes := (response h.issued.prepared post).1
  change Discv5.Imported.Secp256k1Sign.Supplier.Writes _ _ c.cpu.regs.rdx t.regs.rax _ at writes
  have bound : t.regs.rax.toNat ≤ 23 := by
    rcases compact_status writes with z|z|z|z|z <;> rw [z] <;> decide
  have regs := (status_branch back.back post.live bound h.mid h.exit).2.2.2.1
  refine ⟨back,?_,post.live,bound,?_⟩
  · unfold afterSign
    rw [regs];rfl
  · rw [back.back,BitVec.add_assoc];exact h.mid

theorem SignRetired.public (a : SignRetired base state initial x sk m t)
    (b : SignRetired base state start x sk' m' t')
    (rc : t.regs.rax = t'.regs.rax) :
    parentTrace (statusOps (t.regs.rax)) t =
      parentTrace (statusOps (t'.regs.rax)) t' ∧
    (afterSign t).regs.rax = (afterSign t').regs.rax := by
  constructor
  · rw [status_events a.live a.small a.jump,status_events b.live b.small b.jump,
      a.resume.back,b.resume.back,rc]
  · rw [a.rc,b.rc,rc]

theorem AtSigner.pair
    (a : AtSigner l base state initial x sk m s c scope)
    (b : AtSigner l base state start x sk' m' s' d scope')
    (left : Crypto.X86_64.Environment scope) (right : Crypto.X86_64.Environment scope')
    (tick j : Nat) (stack : workPtr initial = workPtr start) (release : (reference x sk).1 = (reference x sk').1) :
    ∃ t t' events, Scheduled c left tick events t ∧ Scheduled d right j events t' ∧
      SignRetired base state initial x sk m t ∧ SignRetired base state start x sk' m' t' ∧
      t.regs.rax = t'.regs.rax := by
  have same := a.issued.public (d := d) (s' := s') (m' := m') (sk' := sk') (stack.symm ▸ b.issued)
  obtain ⟨t,t',trace,one,two,_,_,rc⟩ :=
    sign_pair a.issued.prepared b.issued.prepared a.loan b.loan tick j left right
      same release
  exact ⟨t,t',trace,one,two,a.retired one,b.retired two,rc⟩

end Discv5.RecordBuild.X86_64
