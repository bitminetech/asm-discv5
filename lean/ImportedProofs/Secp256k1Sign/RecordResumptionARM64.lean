import ImportedProofs.Secp256k1Sign.RecordSignHoldARM64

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

structure Resumption (base state : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (initial t u : State) : Prop where
  back : t.pc = base + 0xbc
  pc : u.pc = base + (if u.readReg64 .x0 = 0 then 0xcc else 0x120)
  top : u.sp = (workPtr initial)
  ptr : u.readReg64 .x19 = state
  count : u.readReg64 .x20 = BitVec.ofNat 64 (payload x).length
  live : u.status = .Running
  result : SignResult state (workPtr initial) x sk m u.mem (u.readReg64 .x0)
  saved : Saved initial u

theorem Issued.retire {initial : State} {child : Nested false .linux (target l base .sign)}
    (h : Issued l base state (workPtr initial) x sk m s child)
    (post : Published false .linux (target l base .sign) child.cpu t)
    (kept : Preserved child scope t)
    (held : Held scope state (workPtr initial) (target l base .sign))
    (room : SignSpace state (workPtr initial) 2032)
    (save : ∀ q, savedAt initial q → scope.protected q)
    (prior : Saved initial s) (callPC : s.pc = base + 0xac) :
    Resumption base state x sk m initial t (afterSign t) := by
  have pos : SignPosition state (workPtr initial) child.cpu :=
    ⟨h.key,h.hash,h.dst,h.stack⟩
  have priorSaved := h.saved post kept (fun q hit => ⟨save q hit,pos.saved _ hit⟩)
    prior callPC
  obtain ⟨back,pc,top,ptr,count,live,result⟩ := h.resume room.toSpace post kept
    (fun q hit => ⟨held.live q hit,pos.protect room _ hit⟩)
  exact ⟨back,pc,top,ptr,count,live,result,priorSaved⟩

variable {initial u : State}

theorem Resumption.failed (h : Resumption base state x sk m initial t u)
    (failed : u.readReg64 .x0 ≠ 0) : ExitPoint base state (workPtr initial) x sk m u ∧ Saved initial u :=
  ⟨ExitPoint.sign_error h.result failed h.pc h.top h.live,h.saved⟩

theorem Resumption.success (h : Resumption base state x sk m initial t u)
    (success : u.readReg64 .x0 = 0) :
    u.pc = base + listStart .record ∧
    SignResult state (workPtr initial) x sk m u.mem 0 := by
  have pc := h.pc
  rw [if_pos success] at pc
  exact ⟨pc,success ▸ h.result⟩

end Discv5.RecordBuild.ARM64
