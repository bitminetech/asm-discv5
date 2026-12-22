import ImportedProofs.Secp256k1Sign.StepCountX86_64
import ImportedProofs.Secp256k1Sign.StepWalk

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def separated (s : Cpu) (n : Nat) :=
  ∀ i < n, ∀ j < 8, position s + BitVec.ofNat 64 i ≠ s.regs.rsp + 8 + BitVec.ofNat 64 j

theorem Advanced.walk {s t : Cpu} {base : Val} (h : Advanced s t base)
    {b p n size kind} (w : Walk s.mem.read (position s) (limit s) (eventCount s) b p n)
    (x : Item s.mem.read (position s) (limit s) b p n size kind) (apart : separated s n) :
    (eventCount t).toNat = (eventCount s).toNat+1 ∧
    Walk t.mem.read (position t) (limit t) (eventCount t) b (p+size.toNat) (n-size.toNat) := by
  have sz : sizeWord s = size := x.size_eq (qword_view s.mem _ _)
  have pos : position t = position s + size := by rw [position,h.args,sz]; rfl
  rw [h.limit_eq,h.count_eq,pos]
  exact ⟨(w.step x).1,w.advance x (fun i hi => h.outside _ (apart i hi))⟩

end Discv5.Step.X86_64
