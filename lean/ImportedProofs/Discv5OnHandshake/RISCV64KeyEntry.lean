import ImportedProofs.Discv5OnHandshake.RISCV64KeyLayout
import ImportedProofs.Discv5OnHandshake.KeyResult
import Equal.Discv5DeriveKeysRISCV64

namespace Discv5.DeriveKeys.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open OnHandshake (Pointers keyBuffers derivation read_input)
open OnHandshake.RISCV64 (AtChild key_layout key_arguments sitePC resumeSite)
open OnMessagePacket (challengeSlot Retained)
open PacketEncode.RISCV64 (ramView)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure KeyHost (k : LinkLayout) (w : World) (p : Bucket.RISCV64.Placement)
    (place : Copy.RISCV64.Placement) (l : SendMessage.Layout) : Prop where
  access : Grants k w.initial
  ecdh : ECDHPlatform k w.initial
  copy : CopyImage w.initial
  digest : ExpandImage (hmacBase k w.initial) w.initial
  extractLink : (Setup.extract.link w.initial).toNat % 2 = 0
  expandLink : (Setup.expand.link w.initial).toNat % 2 = 0
  image : Installed k w.initial.pc w.initial.mem
  apart : ∀ a, (w.initial.mem.perm a).x = true → ¬ (stack w.initial).Contains a
  targets : ∀ edge : Edge, Sail.BitVec.access (w.initial.pc + edge.targetOffset k) 0 = 0#1
  copies : CopyHost w place
  window : DigestWindow (hmacBase k w.initial) w.initial
  padding : w.initial.mem.canExec (ecdhBase k w.initial) (byteLength instructions + 2) = true
  backing : ∀ a, w.memory.backing a = p.physical a
  observed : ∀ a, Retained l a → w.memory.observed a

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {w : World} {p : Bucket.RISCV64.Placement} {place : Copy.RISCV64.Placement}
  {k : LinkLayout} {i : OnHandshake.Input}

def keyInvocation (v : l.Valid d) (bound : j < 32) (call : AtChild base l q .derive w.entered)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k w p place l)
    (even : sitePC base (resumeSite .derive) &&& ~~~(1#64) = sitePC base (resumeSite .derive)) :
    Invocation k := by
  have h := key_layout v bound call work state slot w.entry.regs
  have lr : (w.entered.regs.get? .x1).map id = some (w.initial.reg 1) := w.entry.regs.gprs 1
  rw [Option.map_id,id_eq,call.link] at lr
  rw [Option.some.inj lr] at even
  exact ⟨w,⟨⟨⟨h,host.access,host.ecdh,even⟩,host.copy,host.digest,host.extractLink,host.expandLink⟩,
    host.image,host.apart,host.targets⟩,place,host.copies,host.window,host.padding⟩

theorem key_input (v : l.Valid d) (bound : j < 32) (call : AtChild base l q .derive w.entered)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k w p place l)
    (data : (keyBuffers l j).input (ramView p w.entered) = derivation i j) :
    inputs w.initial = derivation i j := by
  have geometry := key_layout v bound call work state slot w.entry.regs
  have args := key_arguments call work state slot w.entry.regs
  have loan := OnHandshake.key_loan v bound
  have eq : (buffers w.initial).input w.initial.mem =
      (buffers w.initial).input (ramView p w.entered) := by
    apply read_input geometry.buffersValid
    intro a shared
    rw [args] at shared
    have seen : Retained l a := by
      rcases shared with key|peer|salt|ids
      · exact .inl (.inr (.inr (loan.privateKey.2 a key)))
      · exact .inl (.inl (loan.publicKey.2 a peer))
      · exact .inl (.inr (.inr (loan.salt.2 a salt)))
      · exact .inl (.inl (loan.parties.2 a ids))
    have byte := w.entry.ram a (host.observed a seen)
    rw [host.backing] at byte
    exact byte.symm
  rw [inputs,eq,args,data]

end Discv5.DeriveKeys.RISCV64
