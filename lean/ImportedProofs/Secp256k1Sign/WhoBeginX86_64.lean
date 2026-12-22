import ImportedProofs.Secp256k1Sign.WhoArrivalX86_64
import ImportedProofs.Secp256k1Sign.WhoSampledX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

structure KeyGrants (a : BorrowScope) (auth : Authority) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (sha : Val) (d : UInt32) (g : Authority) (u : Cpu) : Prop where
  push : ∀ p, held i p ∨ i.layout.actions.Contains p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b
  queue : ∀ p, i.layout.actions.Contains p → a.protected p ∧ ¬auth.writable p
  stack : Within (Reseed.X86_64.privateStack u) i.layout.stack
  address : canonical (target l s.rip .publicKey) = true
  grant : Random.X86_64.Entry (target l s.rip .drawKey) sha d u g
  next : ∀ v xs, Drew l s i sha d g u v xs →
    CallResources (target l s.rip .publicKey) auth a (invokeSite l .publicKey v)
  rights : ∀ p, held i p → ¬(pointArea i).Contains p → a.protected p ∧ ¬auth.writable p

variable {l : LinkLayout} {s u v : Cpu} {i : Input} {j : Nat} {t : Cpu} {b : RequestFind.X86_64.Authority}
    {trace : List RequestFind.X86_64.Access}

def drawEntry (l : LinkLayout) (v : Cpu) := invokeSite l .drawKey v

theorem Arrived.scalar {a : BorrowScope} {auth g : Authority} {sha : Val} {d : UInt32}
    (h : Arrived b l s i t trace) (o : Opening b l s i) (w : waiting i = some j)
    (site : u = drawEntry l (dispatch l i t))
    (targetOK : canonical (target l s.rip .drawKey) = true)
    (assets : KeyGrants a auth l s i j sha d g u) :
    ScalarStart a auth l s i j sha d g u ∧ PacketEncode.SameBytes i.mem (byteView u.mem) i.layout.actions := by
  obtain ⟨call,mem⟩ := h.gate.draw w targetOK
  have atCall : DrawKey l s i j u := by rw [site]; exact call
  have keep : ∀ q, held i q ∨ i.layout.actions.Contains q → (byteView u.mem).read8 q = i.mem.read8 q := by
    intro q seen
    rw [site,drawEntry,mem,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    · exact h.kept q seen
    · exact assets.push q seen
  exact ⟨⟨atCall,o.valid,o.input,w,fun q hit => keep q (.inl hit),
    assets.stack,fun p seen => assets.push p (.inl seen),assets.address,o.exitOK,
    assets.grant,assets.next,assets.rights⟩,
    o.valid.actions.1,fun q hit => keep q (.inr hit)⟩

end Discv5.OnWhoareyou.X86_64
