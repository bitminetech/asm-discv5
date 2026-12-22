import ImportedProofs.Secp256k1Sign.DatagramFinishX86_64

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

open Crypto.P256.PointLoad.X86_64 (parentTrace)
variable {h : Handler}

structure Tail (A : Authority) (l : LinkLayout) (s : Cpu) (h : Handler) (t : Cpu) : Prop where
  pc : t.rip = resume s.rip h
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp-56
  code : Installed l A.executable s.rip t
  saved : RecordBuild.X86_64.Saved s t
  exit : canonical (s.rip+208) = true
  branch : ReturnGrants A l t h
  read : DataGrants A (block l .exit) (rejoin l h t)

theorem Tail.exit_site (a : Tail A l s h t) : AtSite s.rip (s.regs.rsp-56) .exit (rejoin l h t) := by
  rw [rejoin_effect l s.rip h t a.pc a.live a.exit]
  exact ⟨rfl,a.stack,a.live⟩

theorem Tail.close (a : Tail A l s h t) (live : s.ms = none)
    (hit : canonical (returnPC s) = true) (sep : ∀ q, A.executable q → ¬A.writable q) :
    let w := rejoin l h t
    let z := execute (block l .exit) w
    ReturnPath A l t h ∧ LocalRun A l .exit w ∧ Returned s w z ∧ z.mem = t.mem := by
  obtain ⟨path,pc,mem,regs,ok⟩ := return_path h a.pc a.live a.exit a.code sep a.branch
  have ip := rejoin_effect l s.rip h t a.pc a.live a.exit
  have saved : RecordBuild.X86_64.Saved s (rejoin l h t) := by rw [ip];exact a.saved
  have code : Installed l A.executable s.rip (rejoin l h t) := by
    rw [ip]
    exact ⟨a.code.fit,a.code.loaded,a.code.executable⟩
  obtain ⟨run,abi,keep⟩ := finish live pc a.exit_site.top ok hit saved code sep a.read
  exact ⟨path,run,abi,keep.trans mem⟩

def tailEvents (l : LinkLayout) (h : Handler) (t : Cpu) :=
  (match h with
    | .message => parentTrace (block l .afterMessage) t
    | .whoareyou => parentTrace (block l .afterChallenge) t
    | .handshake => [],
   parentTrace (block l .exit) (rejoin l h t))

theorem Tail.public {v : Cpu} {B : Authority} (a : Tail A l s h t) (c : Tail B l u h v)
    (pc : s.rip = u.rip) (stack : s.regs.rsp = u.regs.rsp) :
    tailEvents l h t = tailEvents l h v := by
  have site : AtSite s.rip (s.regs.rsp-56) .exit (rejoin l h v) := by rw [pc,stack];exact c.exit_site
  have finishEq := a.exit_site.public site l (a.exit_site.top.trans site.top.symm)
  have ip : t.rip = v.rip := by rw [a.pc,c.pc,pc]
  unfold tailEvents
  rw [finishEq]
  cases h with
  | message => rw [block_public l .afterMessage a.live c.live ip trivial]
  | whoareyou => rw [block_public l .afterChallenge a.live c.live ip trivial]
  | handshake => rfl

end Discv5.OnDatagram.X86_64
