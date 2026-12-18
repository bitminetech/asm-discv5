import ImportedProofs.Discv5OnHandshake.X86_64KeyLayout
import ImportedProofs.Discv5OnHandshake.KeyResult
import Equal.Discv5DeriveKeysX86_64

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Baseline (Authority)
open OnHandshake (Pointers keyBuffers derivation)
open OnHandshake.X86_64 (AtChild key_layout key_arguments sitePC resumeSite)
open OnMessagePacket (challengeSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure KeyHost (k : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  access : Grants k s a
  ecdh : ECDHPlatform k s a
  copy : CopyImage s a
  digest : ExpandImage (hmacBase k s) s a
  branch : canonical (s.rip + 434#64) = true
  skip : canonical (s.rip + 439#64) = true
  extractLink : canonical (Setup.extract.link s) = true
  expandLink : canonical (Setup.expand.link s) = true
  image : loaded (chunks k) s.rip s
  text : CodeAuthority (chunks k) s.rip a
  targets : ∀ edge : Edge, canonical (s.rip + BitVec.ofInt 64 (edge.destinationOffset k)) = true
  rights : ScopedAuthority (scope k s) a
  codeApart : ∀ p, (scope k s).shared p → ¬ (buffers s).shared p → ¬(scope k s).exclusive p
  link : Detached k s

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {s : Cpu} {a : Authority} {k : LinkLayout} {i : OnHandshake.Input}

def keyInvocation (v : l.Valid d) (bound : j < 32) (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k s a)
    (canonicalPC : canonical (sitePC base (resumeSite .derive)) = true) : Invocation k := by
  have h := key_layout v bound call work state slot
  refine ⟨s,a,⟨⟨⟨h,host.access,host.ecdh,call.live,host.branch,?_⟩,host.copy,host.digest,
    call.forward,host.extractLink,host.expandLink,host.skip⟩,
    host.image,host.text,host.targets⟩,host.rights,?_,host.link⟩
  · rw [← call.link] at canonicalPC
    exact canonicalPC
  · intro p shared exclusive
    by_cases data : (buffers s).shared p
    · exact h.buffersValid.apart p exclusive data
    · exact host.codeApart p shared data exclusive

theorem key_input (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (data : (keyBuffers l j).input (byteView s.mem) = derivation i j) :
    inputs s = derivation i j := by
  rw [inputs,key_arguments call work state slot,data]

end Discv5.DeriveKeys.X86_64
