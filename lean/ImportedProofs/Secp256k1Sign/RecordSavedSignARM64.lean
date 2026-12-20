import ImportedProofs.Secp256k1Sign.RecordSavedHashARM64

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

theorem Issued.saved {initial : State} (h : Issued l base state (workPtr initial) x sk m s c)
    (post : Published fast os (target l base .sign) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, savedAt initial q → scope.protected q ∧
      ¬(borrowScope fast os (target l base .sign) c.cpu).exclusive q)
    (prior : Saved initial s) (callPC : s.pc = base + 0xac) :
    Saved initial (afterSign t) := by
  apply prior.keep
  intro q hit
  have preserved := kept q (protectedAt q hit).1 (protectedAt q hit).2
  have pc : t.pc = base + 0xbc := post.pc.trans h.back
  have ram := (status_branch pc).2.1
  obtain ⟨_,_,_,mem,_⟩ := sign_args l callPC
  rw [afterSign,ram,preserved,h.call,signCall,mem]

end Discv5.RecordBuild.ARM64
