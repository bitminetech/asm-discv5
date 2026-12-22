import ImportedProofs.Secp256k1Sign.DatagramBranchX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def resume (base : Word) (h : Handler) :=
  base + BitVec.ofNat 64 (site h.edge + 5)

def dispatchTo (l : LinkLayout) (h : Handler) (s : Cpu) :=
  execute (block l (.call h.edge)) s

theorem dispatch_effect (l : LinkLayout) (base : Word) (h : Handler) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (site h.edge))
    (live : s.ms = none) (hit : canonical (target l base h.edge) = true) :
    let t := dispatchTo l h s
    t.rip = target l base h.edge ∧ t.mem.readSize .q t.regs.rsp = resume base h ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp-8) (resume base h) ∧ t.regs.rsp = s.regs.rsp-8 ∧
    t.ms = none ∧ t.flags.df = s.flags.df ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.rdi = s.regs.rdi := by
  have call : dispatchTo l h s = enter l h.edge base s :=
    call_effect l h.edge base s live pc hit
  dsimp only
  rw [call]
  exact ⟨rfl,Crypto.X86_64.read64_write64 _ _ _,rfl,rfl,live,rfl,rfl,rfl⟩

def rejoin (l : LinkLayout) (h : Handler) (s : Cpu) :=
  match h with
  | .message => execute (block l .afterMessage) s
  | .whoareyou => execute (block l .afterChallenge) s
  | .handshake => s

theorem rejoin_effect (l : LinkLayout) (base : Word) (h : Handler) (s : Cpu)
    (pc : s.rip = resume base h)
    (live : s.ms = none) (exit : canonical (base+208) = true) :
    rejoin l h s = {s with rip := base+208} := by
  cases h
  · exact afterMessage l s base live pc exit
  · exact afterChallenge l s base live pc exit
  · change s.rip = base + 208 at pc
    rw [← pc]
    rfl

end Discv5.OnDatagram.X86_64
