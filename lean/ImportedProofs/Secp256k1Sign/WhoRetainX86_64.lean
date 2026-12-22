import ImportedProofs.Secp256k1Sign.WhoRetain
import ImportedProofs.Secp256k1Sign.WhoIdleX86_64
import ImportedProofs.Secp256k1Sign.WhoSelectedX86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SendMessage (Generator)
open Discv5.Random.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {i : Input} {s : Cpu}

theorem draw_actions {base sha d authority} {site : Sample}
    (state : s.regs.get .rdi = i.layout.state)
    (dest : output s = site.region i)
    (entry : Entry base sha d s authority)
    {t events} (run : Completed base sha d authority s t events) (valid : i.layout.Valid i.send)
    (sub : SendMessage.Within (Reseed.X86_64.privateStack s) i.layout.stack) :
    PacketEncode.SameBytes (byteView s.mem) (byteView t.mem) i.layout.actions := by
  have keep := (X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : countState s = i.layout.cursor := by
    unfold countState
    rw [state]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro q seen
  have away := site.outside valid sub seen
  have outside : ¬(Reseed.X86_64.privateStack s).Contains q := fun b => away (.inl b)
  have count : ¬(countState s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(output s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q outside count buffer

end Discv5.OnWhoareyou.X86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Init.X86_64.KeyCall

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

theorem PointCall.actions {scope} (_h : PointCall l s i j u)
    {entry : Entry (target l s.rip .publicKey) u (keyContext i) scope}
    {env tick events} (r : Return entry env tick v events)
    (keep : ∀ p, i.layout.actions.Contains p → scope.protected p ∧ ¬entry.authority.writable p)
    (valid : i.layout.Valid i.send) :
    PacketEncode.SameBytes (byteView u.mem) (byteView v.mem) i.layout.actions := by
  refine ⟨valid.actions.1,?_⟩
  intro p seen
  obtain ⟨visible,away⟩ := keep p seen
  rw [byteView_read,byteView_read]
  exact r.ran.readOnly p visible away

end Discv5.OnWhoareyou.X86_64
