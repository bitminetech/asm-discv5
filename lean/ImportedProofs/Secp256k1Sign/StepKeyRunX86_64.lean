import ImportedProofs.Secp256k1Sign.StepKeyFrameX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open OwnedKey.X86_64 (Entry Completed Access Authority)

structure KeyRun (l : LinkLayout) (base : Word) (s u : Cpu) (n : Nat)
    (auth : Authority) (trace : List Access) : Prop where
  live : s.ms = none
  target : canonical (base + BitVec.ofInt 64 (targetOffset l .ownedKey)) = true
  entry : Entry auth (enter l .ownedKey base s)
  done : Completed (enter l .ownedKey base s) u trace
  region : ∀ i < n, outsideKey l base s (position s + BitVec.ofNat 64 i)
  locals : ∀ i < 16, outsideKey l base s (s.regs.rsp + BitVec.ofNat 64 i)
  apart : ∀ i < s.regs.rsi.toNat, ∀ j < 8,
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsp - 8 + BitVec.ofNat 64 j

theorem key_run {l : LinkLayout} {base : Word} {s u : Cpu} {n len : Nat}
    {auth : Authority} {trace : List Access} {q : Word} (h : KeyRun l base s u n auth trace)
    (key : s.regs.rdi = q) (length : s.regs.rsi = BitVec.ofNat 64 len)
    (fits : len < 2^64) (bad : canonical (base+710) = true) (ok : canonical (base+478) = true) :
    let t := keyResume u
    t.rip = base + (if (Probe.owned q len).accepts s.mem.read then 478 else 710) ∧
    t.regs.rax = 3 ∧ Retained s t n := by
  have apart := h.apart
  rw [key,length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at apart
  obtain ⟨ip,err,_⟩ := owned_return l base s u q len key length fits apart bad ok h.entry h.done
  have keep := key_frame l base s u n h.entry h.done h.region h.locals
  have pc := h.done.2.1
  change u.rip = (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).readSize .q (s.regs.rsp-8) at pc
  rw [Discv5.Bucket.X86_64.read_write_word] at pc
  have f := (key_path u base pc h.done.2.2 bad ok).2.2
  exact ⟨ip,err,keep.trans (f.retain n)⟩

end Discv5.Step.X86_64
