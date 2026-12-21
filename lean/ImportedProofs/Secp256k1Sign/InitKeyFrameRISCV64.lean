import ImportedProofs.Secp256k1Sign.InitFirstRISCV64
import ImportedProofs.Secp256k1Sign.InitKeySpace

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Imported.Secp256k1PublicKey.RISCV64

set_option maxRecDepth 37000
set_option maxHeartbeats 2800000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {p : Address}

structure Keyed (f : Frame) (s : CPU) (c : Config) : Prop where
  pos : After f .publicKey s
  result : KeyCall.Outcome c f s
  blank : ∀ i < 2096, 65 ≤ i → stateAt s.mem f.stage i = 0

theorem KeySite.returned {policy} {key : CallIn p policy} {env out tr} (h : KeySite f s)
    (low : 1392 ≤ f.sp.toNat) (high : f.sp.toNat + 176 + 2096 ≤ 2^64)
    (entered : key.cpu = (invoke l f .publicKey s))
    (r : KeyCall.Return key env c out tr) : Keyed f out.1 c := by
  obtain ⟨pos,result⟩ := r.resume h.sitePC h.dst entered
  refine ⟨pos,result,?_⟩
  intro i hi lo
  obtain ⟨stack,dest⟩ := key_space (delta := 176) (depth := 1392) low high lo hi
  let q := f.stage + BitVec.ofNat 64 i
  have sp : key.cpu.reg 2 = f.sp := by rw [entered];exact (h.sitePC.invoke_fixed (l := l)).stack
  have dst : key.cpu.reg 11 = f.stage + 32 := by
    rw [entered,← h.dst]
    simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  have st : ¬ (fullStack key.cpu).Contains q := by rw [fullStack,sp];exact stack
  have de : ¬ (outputArea key.cpu).Contains q := by rw [outputArea,dst];exact dest
  have keep := Crypto.ARM64.Imported.read8_of_cell q (r.post.frame q st de)
  rw [entered] at keep
  simp (config := {decide := true}) only [invoke,entryState,CPU.put] at keep
  exact keep.trans (h.zero i hi)

structure SecretSite (f : Frame) (s : CPU) (d : Fn) : Prop where
  sitePC : At f s (site .secret)
  dst : s.reg 10 = f.stage
  src : s.reg 11 = f.config
  len : s.reg 12 = 32
  encoded : Encoded s.mem (f.stage + 32) d
  blank : ∀ i < 2096, 65 ≤ i → stateAt s.mem f.stage i = 0

theorem Keyed.valid (h : Keyed f s c) (ok : c.scalar = some d) :
    SecretSite f (evalArgs copyArgs (evalArgs keyTest s)) d := by
  obtain ⟨pos,mem,enc⟩ := key_valid h.pos h.result ok
  obtain ⟨sitePC,keep,dst,src,len⟩ := pos.copy_call
  refine ⟨sitePC,dst,src,len,?_,?_⟩
  · rw [keep]
    exact enc
  · rw [keep,mem]
    exact h.blank

end Discv5.Init.RISCV64
