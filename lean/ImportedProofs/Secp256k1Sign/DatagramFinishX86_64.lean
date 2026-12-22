import ImportedProofs.Secp256k1Sign.DatagramRouteRunX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
variable {base : Word} {A : Authority}

def ReturnPath (A : Authority) (l : LinkLayout) (s : Cpu) : Handler → Prop
  | .message => LocalRun A l .afterMessage s
  | .whoareyou => LocalRun A l .afterChallenge s
  | .handshake => True

def ReturnGrants (A : Authority) (l : LinkLayout) (s : Cpu) : Handler → Prop
  | .message => DataGrants A (block l .afterMessage) s
  | .whoareyou => DataGrants A (block l .afterChallenge) s
  | .handshake => True

theorem return_path (h : Handler) (pc : s.rip = resume base h) (live : s.ms = none)
    (exit : canonical (base+208) = true) (code : Installed l A.executable base s)
    (sep : ∀ q, A.executable q → ¬A.writable q) (grant : ReturnGrants A l s h) :
    ReturnPath A l s h ∧ (rejoin l h s).rip = base+208 ∧
      (rejoin l h s).mem = s.mem ∧ (rejoin l h s).regs = s.regs ∧ (rejoin l h s).ms = none := by
  rw [rejoin_effect l base h s pc live exit]
  refine ⟨?_,rfl,rfl,rfl,live⟩
  cases h with
  | message =>
    have atJump : AtSite base s.regs.rsp .afterMessage s := ⟨pc,rfl,live⟩
    exact (atJump.run rfl code sep grant (by rw [afterMessage l s base live pc exit];exact live)).1
  | whoareyou =>
    have atJump : AtSite base s.regs.rsp .afterChallenge s := ⟨pc,rfl,live⟩
    exact (atJump.run rfl code sep grant (by rw [afterChallenge l s base live pc exit];exact live)).1
  | handshake => trivial

theorem finish (live : s.ms = none) (pc : t.rip = s.rip+208)
    (top : t.regs.rsp = s.regs.rsp-56) (active : t.ms = none)
    (hit : canonical (returnPC s) = true) (saved : RecordBuild.X86_64.Saved s t)
    (code : Installed l A.executable s.rip t) (sep : ∀ q, A.executable q → ¬A.writable q)
    (grant : DataGrants A (block l .exit) t) :
    let z := execute (block l .exit) t
    LocalRun A l .exit t ∧ Returned s t z ∧ z.mem = t.mem := by
  have h := open_frame s live
  have keep : ∀ j < 56, t.mem.read (savedBase s + BitVec.ofNat 64 j) =
      (execute prepare s).mem.read (savedBase s + BitVec.ofNat 64 j) := by
    rw [h.memory]
    exact saved
  obtain ⟨abi,mem⟩ := restore l h keep (top.trans h.stack.symm) live active hit
  have atEnd : AtSite s.rip t.regs.rsp .exit t := ⟨pc,rfl,active⟩
  exact ⟨(atEnd.run rfl code sep grant abi.live).1,abi,mem⟩

end Discv5.OnDatagram.X86_64
