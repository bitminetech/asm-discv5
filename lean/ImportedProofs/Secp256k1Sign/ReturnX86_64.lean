import ImportedProofs.Secp256k1Sign.LaunchX86_64
import Proofs.Discv5IDVerifyX86CallerABI

namespace Discv5.IDSign.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier (Writes status)

set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.IDVerify.X86_64.CallerABI (leave leave_effect)

theorem exit_ops (layout : LinkLayout) :
    [153,160,162,164,166,168,169,170].map (decodeAt layout) = leave.map some := by
  cases layout <;> decide +kernel

structure Frame (entry body : Cpu) : Prop where
  live : body.ms = none
  target : canonical (returnPC entry) = true
  stack : body.regs.get .rsp = entry.regs.get .rsp - 248#64
  link : body.mem.readSize .q (entry.regs.get .rsp) = returnPC entry
  saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase entry + BitVec.ofNat 64 (savedOffset i)) =
    entry.regs.get (savedReg i)

theorem Resumed.returned {fast os base start s x} {c : Nested fast os base} {out entry : Cpu}
    (h : Resumed start s x c out) (frame : Frame entry (translate out)) :
    let final := execute leave (translate out)
    Returned entry (translate out) final ∧
    final.regs.get .rax = BitVec.ofNat 64 (status (reference x)) ∧
    Writes (byteView c.cpu.mem) (byteView final.mem) (s.regs.get .r15)
      (out.regs.get .rax) (reference x) := by
  have e := leave_effect _ _ frame.live frame.target frame.stack frame.link frame.saved
  refine ⟨e,e.status.trans h.result,?_⟩
  rw [e.memory]
  exact h.written

end Discv5.IDSign.X86_64
