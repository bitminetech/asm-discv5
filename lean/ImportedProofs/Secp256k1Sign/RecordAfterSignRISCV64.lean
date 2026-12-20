import ImportedProofs.Secp256k1Sign.RecordIssueRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t : CPU} {n v : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {env : Policy layout p} {tick : Nat} {seen : List Access}
    {c d : Nested (linkedAddress l + relative l .sign)}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.RISCV64 (Published borrowScope)
open Discv5.IDSign.RISCV64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

def afterSign (t : CPU) := stopOnError.step (Discv5.IDSign.RISCV64.translate t)

theorem Issued.resume (h : Issued l state work x sk m s c)
    (room : Space state work) (post : Published (linkedAddress l + relative l .sign) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, liveAt state work q → scope.protected q ∧
      ¬(borrowScope (linkedAddress l + relative l .sign) c.cpu).exclusive q)
    (code : CallerCode l t) :
    let u := afterSign t
    t.pc = linkedAddress l + 0xaa ∧
    LogicalLocalPath l (linkedAddress l) t (statusSites l (t.reg 10)) u ∧
    u.pc = linkedAddress l + (if u.reg 10 = 0 then 0xb4 else 0xfa) ∧
    u.reg 2 + 112 = work ∧ u.reg 9 = state ∧
    u.reg 18 = BitVec.ofNat 64 (payload x).length ∧
    SignResult state work x sk m u.mem (u.reg 10) := by
  have pc : t.pc = linkedAddress l + 0xaa := post.pc.trans h.back
  have writes := (response h.prepared post).1
  rw [h.dst] at writes
  have signed := h.hashed.signed room writes (fun q hit =>
    kept q (protectedAt q hit).1 (protectedAt q hit).2)
  simp only [afterSign]
  obtain ⟨ip,mem,sp,st,n,rc⟩ := status_branch pc
  refine ⟨pc,status_path code pc,?_,?_,st.trans ((post.saved 2).trans h.stateReg),
    n.trans ((post.saved 3).trans h.count),?_⟩
  · simpa only [rc] using ip
  · rw [sp];exact (congrArg (fun q => q + 112) post.stack).trans h.stack
  · rw [mem,rc];exact signed

end Discv5.RecordBuild.RISCV64
