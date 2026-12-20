import ImportedProofs.Secp256k1Sign.RecordIssueX86_64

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
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.X86_64 (Published borrowScope)
open Discv5.IDSign.X86_64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

def afterSign (t : Cpu) := execute (statusOps t.regs.rax) t

theorem Issued.resume (h : Issued l base state work x sk m s c)
    (room : Space state work) (post : Published fast os (base + BitVec.ofInt 64 (targetOffset l .sign)) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, liveAt state work q → scope.protected q ∧
      ¬(borrowScope fast os (base + BitVec.ofInt 64 (targetOffset l .sign)) c.cpu).exclusive q)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true) :
    let u := afterSign t
    t.rip = base + 211 ∧
    u.rip = base + (if u.regs.rax = 0 then 222 else 327) ∧
    u.regs.rsp = work ∧ u.regs.rbx = state ∧
    u.regs.rbp = BitVec.ofNat 64 (payload x).length ∧ u.ms = none ∧
    SignResult state work x sk m (byteView u.mem) (u.regs.rax) := by
  have pc : t.rip = base + 211 := post.pc.trans h.back
  have writes := (response h.prepared post).1
  change Discv5.Imported.Secp256k1Sign.Supplier.Writes _ _ c.cpu.regs.rdx t.regs.rax _ at writes
  rw [h.dst] at writes
  have signed := h.hashed.signed room writes (fun q hit =>
    kept q (protectedAt q hit).1 (protectedAt q hit).2)
  simp only [afterSign]
  have bound : t.regs.rax.toNat ≤ 23 := by
    rcases compact_status writes with z|z|z|z|z <;> rw [z] <;> decide
  obtain ⟨ip,live,mem,regs,_⟩ := status_branch pc post.live bound mid exit
  have st : t.regs.rbx = state := (post.saved 0).trans h.stateReg
  have n : t.regs.rbp = BitVec.ofNat 64 (payload x).length := (post.saved 1).trans h.count
  have sp : t.regs.rsp = work := by
    have hsp : t.regs.rsp = c.cpu.regs.rsp + 8#64 := post.stack
    rw [hsp,h.stack];bv_omega
  simp only [regs,mem]
  exact ⟨pc,ip,sp,st,n,live,signed⟩

end Discv5.RecordBuild.X86_64
