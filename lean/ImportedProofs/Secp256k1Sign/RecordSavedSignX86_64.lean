import ImportedProofs.Secp256k1Sign.RecordSavedHashX86_64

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

theorem Issued.saved {initial : Cpu} (h : Issued l base state (workPtr initial) x sk m s c)
    (post : Published fast os (base + BitVec.ofInt 64 (targetOffset l .sign)) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, savedAt initial q → scope.protected q ∧
      ¬(borrowScope fast os (base + BitVec.ofInt 64 (targetOffset l .sign)) c.cpu).exclusive q)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true)
    (prior : Saved initial s) (live : s.ms = none) (stack : s.regs.rsp = workPtr initial) :
    Saved initial (afterSign t) := by
  apply prior.keep
  intro q hit
  have preserved := kept q (protectedAt q hit).1 (protectedAt q hit).2
  have pc : t.rip = base + 211 := post.pc.trans h.back
  have writes := (response h.prepared post).1
  change Discv5.Imported.Secp256k1Sign.Supplier.Writes _ _ c.cpu.regs.rdx t.regs.rax _ at writes
  have bound : t.regs.rax.toNat ≤ 23 := by
    rcases compact_status writes with z|z|z|z|z <;> rw [z] <;> decide
  obtain ⟨_,_,ram,_⟩ := status_branch pc post.live bound mid exit
  obtain ⟨_,_,mem,sp,_⟩ := sign_args live
  have step : LocalWrite (workPtr initial) true (byteView s.mem) (byteView c.cpu.mem) := by
    rw [h.call]
    change LocalWrite _ _ _ (byteView ((execute signArgs s).mem.writeSize .q
      ((execute signArgs s).regs.rsp - 8#64) _))
    rw [mem,sp,stack]
    exact return_write _ _ _
  rw [afterSign,ram,preserved]
  exact step.outside q (saved_off initial q hit)

end Discv5.RecordBuild.X86_64
