import ImportedProofs.Secp256k1Sign.RecordSignHoldRISCV64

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

structure Resumption (l : LinkLayout) (state : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (initial t u : CPU) : Prop where
  back : t.pc = linkedAddress l + 0xaa
  path : LogicalLocalPath l (linkedAddress l) t (statusSites l (t.reg 10)) u
  pc : u.pc = linkedAddress l + (if u.reg 10 = 0 then 0xb4 else 0xfa)
  top : u.reg 2 + 112 = (workPtr initial)
  ptr : u.reg 9 = state
  count : u.reg 18 = BitVec.ofNat 64 (payload x).length
  result : SignResult state (workPtr initial) x sk m u.mem (u.reg 10)
  saved : Saved initial u

theorem Issued.retire {initial : CPU} {child : Nested (linkedAddress l + relative l .sign)}
    (h : Issued l state (workPtr initial) x sk m s child)
    (post : Published (linkedAddress l + relative l .sign) child.cpu t)
    (kept : Preserved child scope t)
    (held : Held scope state (workPtr initial) (linkedAddress l + relative l .sign))
    (room : SignSpace state (workPtr initial) 2224)
    (save : ∀ q, savedAt initial q → scope.protected q)
    (prior : Saved initial s) (code : CallerCode l t) :
    Resumption l state x sk m initial t (afterSign t) := by
  have pos : SignPosition state (workPtr initial) child.cpu :=
    ⟨h.key,h.hash,h.dst,by rw [← h.stack];bv_omega⟩
  have priorSaved := h.saved post kept (fun q hit => ⟨save q hit,pos.saved _ hit⟩)
    prior
  obtain ⟨back,path,pc,top,ptr,count,result⟩ := h.resume room.toSpace post kept
    (fun q hit => ⟨held.live q hit,pos.protect room _ hit⟩) code
  exact ⟨back,path,pc,top,ptr,count,result,priorSaved⟩

variable {initial u : CPU}

theorem Resumption.failed (h : Resumption l state x sk m initial t u)
    (failed : u.reg 10 ≠ 0) : ExitPoint l state (workPtr initial) x sk m u ∧ Saved initial u :=
  ⟨ExitPoint.sign_error h.result failed h.pc h.top,h.saved⟩

theorem Resumption.success (h : Resumption l state x sk m initial t u)
    (success : u.reg 10 = 0) :
    u.pc = linkedAddress l + BitVec.ofNat 64 (listStart .record) ∧
    SignResult state (workPtr initial) x sk m u.mem 0 := by
  have pc := h.pc
  rw [if_pos success] at pc
  exact ⟨pc,success ▸ h.result⟩

end Discv5.RecordBuild.RISCV64
