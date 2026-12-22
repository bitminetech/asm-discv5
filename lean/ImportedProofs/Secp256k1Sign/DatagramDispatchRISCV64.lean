import ImportedProofs.Secp256k1Sign.DatagramBranchRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def resume (base : Word) (h : Handler) :=
  base + BitVec.ofNat 64 (site h.edge + 4)

def dispatchTo (l : LinkLayout) (base : Word) (h : Handler) (s : CPU) :=
  entryState l h.edge base s

theorem dispatch_effect (l : LinkLayout) (base : Word) (h : Handler) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (site h.edge)) :
    let t := dispatchTo l base h s
    t.pc = target l base h.edge ∧ t.reg 1 = resume base h ∧
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧ t.reg 10 = s.reg 10 := by
  refine ⟨rfl,?_,rfl,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [dispatchTo,entryState,CPU.put,CPU.reg,CPU.advance,pc,
      resume,BitVec.add_assoc]
  cases h <;> rfl

def rejoin (h : Handler) (s : CPU) :=
  match h with
  | .message => skipMessage.step s
  | .whoareyou => skipChallenge.step s
  | .handshake => s

theorem rejoin_effect (base : Word) (h : Handler) (s : CPU)
    (pc : s.pc = resume base h) :
    rejoin h s = {s with pc := base+192} := by
  cases h
  · exact afterMessage s base pc
  · exact afterChallenge s base pc
  · change s.pc = base + 192 at pc
    rw [← pc]
    rfl

end Discv5.OnDatagram.RISCV64
