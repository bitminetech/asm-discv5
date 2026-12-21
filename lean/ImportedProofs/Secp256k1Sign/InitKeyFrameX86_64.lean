import ImportedProofs.Secp256k1Sign.InitFirstX86_64
import ImportedProofs.Secp256k1Sign.InitKeySpace

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Imported.Secp256k1PublicKey.X86_64

set_option maxRecDepth 37000
set_option maxHeartbeats 2800000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {p : Address}

structure Keyed (f : Frame) (s : Cpu) (c : Config) : Prop where
  pos : After f .publicKey s
  result : KeyCall.Outcome c f s
  blank : ∀ i < 2096, 65 ≤ i → stateAt (byteView s.mem) f.stage i = 0

theorem KeySite.returned {scope} {key : KeyCall.Entry p (invoke l f .publicKey s) c scope}
    {env tick tr} (h : KeySite f s)
    (off : OffLink f f.stage 2096)
    (safe : ∀ i < 2096, 65 ≤ i →
      let a := f.stage + BitVec.ofNat 64 i
      scope.protected a ∧ ¬key.authority.writable a)
    (r : KeyCall.Return key env tick t tr) : Keyed f t c := by
  obtain ⟨pos,result⟩ := r.resume h.sitePC h.dst
  refine ⟨pos,result,?_⟩
  intro i hi lo
  obtain ⟨access,readonly⟩ := safe i hi lo
  exact (r.ran.readOnly _ access readonly).trans
    ((h.sitePC.push_keeps (l := l) off i hi).trans (h.zero i hi))

structure SecretSite (f : Frame) (s : Cpu) (d : Fn) : Prop where
  sitePC : At f s (site .secret)
  dst : s.regs.get .rdi = f.stage
  src : s.regs.get .rsi = f.config
  len : s.regs.get .rdx = 32
  encoded : Encoded (byteView s.mem) (f.stage + 32) d
  blank : ∀ i < 2096, 65 ≤ i → stateAt (byteView s.mem) f.stage i = 0

theorem Keyed.valid (h : Keyed f s c) (ok : c.scalar = some d)
    (target : canonical (f.base + 67) = true) :
    SecretSite f (execute copyArgs (execute keyTest s)) d := by
  obtain ⟨pos,mem,enc⟩ := key_valid h.pos h.result ok target
  obtain ⟨sitePC,keep,dst,src,len⟩ := pos.copy_call
  refine ⟨sitePC,dst,src,len,?_,?_⟩
  · rw [keep]
    exact enc
  · rw [keep,mem]
    exact h.blank

end Discv5.Init.X86_64
