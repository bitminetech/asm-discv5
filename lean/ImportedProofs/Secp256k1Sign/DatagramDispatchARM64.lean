import ImportedProofs.Secp256k1Sign.DatagramBranchARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def resume (base : Word) (h : Handler) :=
  base + BitVec.ofNat 64 (site h.edge + 4)

def dispatchTo (l : LinkLayout) (h : Handler) (s : State) :=
  runDecoded (block l (.call h.edge)) s

theorem dispatch_effect (l : LinkLayout) (base : Word) (h : Handler) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site h.edge)) :
    let t := dispatchTo l h s
    t.pc = target l base h.edge ∧ t.readReg64 .lr = resume base h ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ incoming t = incoming s ∧
    t.readReg64 .x0 = s.readReg64 .x0 := by
  have call : dispatchTo l h s = (s.writeReg64 .lr (s.pc + 4)).setPC (target l base h.edge) :=
    call_effect l h.edge base s pc
  dsimp only
  rw [call,pc,BitVec.add_assoc]
  exact ⟨rfl,by cases h <;> rfl,rfl,rfl,rfl,rfl,rfl⟩

def rejoin (l : LinkLayout) (h : Handler) (s : State) :=
  match h with
  | .message => runDecoded (block l .afterMessage) s
  | .whoareyou => runDecoded (block l .afterChallenge) s
  | .handshake => s

theorem rejoin_effect (l : LinkLayout) (base : Word) (h : Handler) (s : State)
    (pc : s.pc = resume base h) :
    rejoin l h s = {s with pc := base+216} := by
  cases h
  · exact afterMessage l s base pc
  · exact afterChallenge l s base pc
  · change s.pc = base + 216 at pc
    rw [← pc]
    rfl

end Discv5.OnDatagram.ARM64
