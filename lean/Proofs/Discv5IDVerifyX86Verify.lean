import Proofs.Discv5IDVerifyX86Call
import ImportedProofs.Secp256k1Verify.X86_64.Serial
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Bucket.X86_64 (read_write_word)

namespace Verify
export Discv5.Imported.Secp256k1Verify.X86_64 (Entry scope CurveConstants FieldConstants
  fullFamily NativeResult acceptedBound)
export Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
end Verify

def verifierCall (layout : LinkLayout) (base : Val) (s : Cpu) : Cpu :=
  Edge.verify.enter layout base s

theorem verify_call {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 0x94#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (spill : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (target : canonical (base + BitVec.ofInt 64 (verifyOffset layout)) = true)
    (admitted : Verify.Entry (verifierCall layout base s) a)
    (rights : ScopedAuthority (Verify.scope (verifierCall layout base s)) a)
    (curve : Verify.CurveConstants (verifierCall layout base s))
    (field : Verify.FieldConstants (verifierCall layout base s))
    (aligned : (verifierCall layout base s).rip.toNat % 8 = 0) :
    let child := verifierCall layout base s
    ∃ out trace,
      LinkedReplay (family base layout) a s
        [(s.rip, Edge.verify.branch layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] child ∧
      LinkedReplay (Verify.fullFamily child.rip) a child trace out ∧ Verify.NativeResult child out ∧
      out.rip = base + 0x99#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      trace.length ≤ Verify.acceptedBound ∧ (∀ e ∈ trace, e.1 ≠ base + 0x99#64) := by
  let child := verifierCall layout base s
  have call := Edge.verify.replay pc live image code spill target
  obtain ⟨out, trace, ran, result, bound, first⟩ := admitted.serial rights curve field aligned
  have link : Verify.returnPC child = base + 0x99#64 := read_write_word _ _ _
  have restored : out.regs.get .rsp = s.regs.get .rsp := by
    rw [result.sp]
    change s.regs.get .rsp - 8#64 + 8#64 = _
    exact BitVec.sub_add_cancel _ _
  exact ⟨out, trace, call, ran, result, result.pc.trans link, restored, bound,
    fun e member equal => first e member (equal.trans link.symm)⟩

end Discv5.IDVerify.X86_64
