import ImportedProofs.Secp256k1Sign.RecordIssueARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.ARM64 (Published borrowScope)
open Discv5.IDSign.ARM64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

def afterSign (t : State) := runDecoded (statusOps (t.readReg64 .x0)) t

theorem Issued.resume (h : Issued l base state work x sk m s c)
    (room : Space state work) (post : Published fast os (target l base .sign) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, liveAt state work q → scope.protected q ∧
      ¬(borrowScope fast os (target l base .sign) c.cpu).exclusive q) :
    let u := afterSign t
    t.pc = base + 0xbc ∧
    u.pc = base + (if u.readReg64 .x0 = 0 then 0xcc else 0x120) ∧
    u.sp = work ∧ u.readReg64 .x19 = state ∧
    u.readReg64 .x20 = BitVec.ofNat 64 (payload x).length ∧ u.status = .Running ∧
    SignResult state work x sk m u.mem (u.readReg64 .x0) := by
  have pc : t.pc = base + 0xbc := post.pc.trans h.back
  have writes := (response h.prepared post).1
  rw [h.dst] at writes
  have signed := h.hashed.signed room writes (fun q hit =>
    kept q (protectedAt q hit).1 (protectedAt q hit).2)
  simp only [afterSign]
  obtain ⟨ip,mem,sp,live,rc,st,n⟩ := status_branch pc
  refine ⟨pc,?_,sp.trans (post.stack.trans h.stack),st.trans ((post.saved 2).trans h.stateReg),
    n.trans ((post.saved 3).trans h.count),live.trans post.live,?_⟩
  · simpa only [rc] using ip
  · rw [mem,rc];exact signed

end Discv5.RecordBuild.ARM64
