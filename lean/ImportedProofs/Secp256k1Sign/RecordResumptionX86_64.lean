import ImportedProofs.Secp256k1Sign.RecordSignHoldX86_64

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

structure Resumption (base state : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (initial t u : Cpu) : Prop where
  back : t.rip = base + 211
  pc : u.rip = base + (if u.regs.rax = 0 then 222 else 327)
  top : u.regs.rsp = (workPtr initial)
  ptr : u.regs.rbx = state
  count : u.regs.rbp = BitVec.ofNat 64 (payload x).length
  live : u.ms = none
  result : SignResult state (workPtr initial) x sk m (byteView u.mem) (u.regs.rax)
  saved : Saved initial u

theorem Issued.retire {initial : Cpu} {child : Nested false .linux (base + BitVec.ofInt 64 (targetOffset l .sign))}
    (h : Issued l base state (workPtr initial) x sk m s child)
    (post : Published false .linux (base + BitVec.ofInt 64 (targetOffset l .sign)) child.cpu t)
    (kept : Preserved child scope t)
    (held : Held scope state (workPtr initial) (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (room : SignSpace state (workPtr initial) 1992)
    (save : ∀ q, savedAt initial q → scope.protected q)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true)
    (prior : Saved initial s) (live : s.ms = none) (stack : s.regs.rsp = workPtr initial) :
    Resumption base state x sk m initial t (afterSign t) := by
  have pos : SignPosition state (workPtr initial) child.cpu :=
    ⟨h.key,h.hash,h.dst,h.stack⟩
  have priorSaved := h.saved post kept (fun q hit => ⟨save q hit,pos.saved _ hit⟩)
    mid exit prior live stack
  obtain ⟨back,pc,top,ptr,count,live,result⟩ := h.resume room.toSpace post kept
    (fun q hit => ⟨held.live q hit,pos.protect room _ hit⟩) mid exit
  exact ⟨back,pc,top,ptr,count,live,result,priorSaved⟩

variable {initial u : Cpu}

theorem Resumption.failed (h : Resumption base state x sk m initial t u)
    (failed : u.regs.rax ≠ 0) : ExitPoint base state (workPtr initial) x sk m u ∧ Saved initial u :=
  ⟨ExitPoint.sign_error h.result failed h.pc h.top h.live,h.saved⟩

theorem Resumption.success (h : Resumption base state x sk m initial t u)
    (success : u.regs.rax = 0) :
    u.rip = base + listStart .record ∧
    SignResult state (workPtr initial) x sk m (byteView u.mem) 0 := by
  have pc := h.pc
  rw [if_pos success] at pc
  exact ⟨pc,success ▸ h.result⟩

end Discv5.RecordBuild.X86_64
