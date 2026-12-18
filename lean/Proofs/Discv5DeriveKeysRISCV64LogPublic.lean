import Proofs.Discv5DeriveKeysRISCV64Journey

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

theorem Block.log_eq {off : Nat} {code : List Site} {ops : List Instruction}
    (block : Block layout off code ops) (pc : s.pc = t.pc)
    (data : Discv5.Reseed.RISCV64.dataTrace ops s = Discv5.Reseed.RISCV64.dataTrace ops t) :
    Log.block s code = Log.block t code :=
  congrArg (Log.mk code.length) (block.public pc data)

theorem Public.start (p : Public s t) (layout : LinkLayout) (es : List (List Access)) :
    Log.start layout s es = Log.start layout t es := by
  have entry := (entry_block layout).log_eq p.pc (by rw [entry_data, entry_data, p.frame])
  rw [Log.start, Log.start, entry, p.pc]

theorem Public.setup (p : Public s t) (layout : LinkLayout) (stage : Setup)
    (act : Active s a) (other : Active t b) (pc : a.pc = b.pc) :
    Log.setup layout s a stage = Log.setup layout t b stage := by
  have block := (stage.segment layout).log_eq pc
    (by rw [Setup.data, Setup.data, act.stack, other.stack, p.frame])
  rw [Log.setup, Log.setup, block, p.pc]

theorem Public.leave (p : Public s t) (layout : LinkLayout)
    (one : ReadyToLeave s a) (two : ReadyToLeave t b) :
    Log.block a (exitSuffix layout) = Log.block b (exitSuffix layout) :=
  (exit_block layout).log_eq (by rw [one.pc, two.pc, p.pc])
    (by rw [exit_data, exit_data, one.stack, two.stack, p.frame])

theorem Success.body_public (one : Success l u) (two : Success k v) (p : Public s t)
    (call : AtReturn layout s u xs) (other : AtReturn layout t v ys) (log : Log) :
    one.body log = two.body log := by
  obtain ⟨salt, label, ids⟩ := one.copies_public two p
  obtain ⟨act, pc, _⟩ := l.toAdmitted.accept call one.scalarOK
  obtain ⟨act', pc', _⟩ := k.toAdmitted.accept other two.scalarOK
  have init := p.setup layout .salt act act' (by rw [pc, pc', p.pc])
  have ex := p.setup layout .extract one.extractReady.source two.extractReady.source
    (by rw [one.saltMove.moved.done.pc, two.saltMove.moved.done.pc, p.pc])
  have lab := p.setup layout .label one.derived.active two.derived.active
    (by rw [one.derived.pc, two.derived.pc, p.pc])
  have ident := p.setup layout .ids one.labelMove.moved.done.active two.labelMove.moved.done.active
    (by rw [one.labelMove.moved.done.pc, two.labelMove.moved.done.pc, p.pc])
  have exp := p.setup layout .expand one.expandReady.source two.expandReady.source
    (by rw [one.idMove.moved.done.pc, two.idMove.moved.done.pc, p.pc])
  simp only [Success.body, Log.move, Log.hash, copySetup, init, ex, lab, ident, exp,
    salt, label, ids, one.extract_public two p, one.expand_public two p]

private theorem jump_public (layout : LinkLayout) (pc : u.pc = v.pc) :
    Log.block u (jumpSites layout) = Log.block v (jumpSites layout) :=
  (jump_block layout).log_eq pc rfl

theorem Success.finish_public (one : Success l u) (two : Success k v) (p : Public s t)
    (call : AtReturn layout s u xs) (other : AtReturn layout t v ys) (log : Log) :
    one.finish log = two.finish log := by
  have pc : one.final.pc = two.final.pc := by rw [one.finalPC, two.finalPC, p.pc]
  have publish := (publish_block layout).log_eq pc (by
    rw [publish_data, publish_data, one.active.stack, two.active.stack,
      one.active.destination, two.active.destination, p.frame, p.pointers])
  have jump := jump_public layout (u := written one.final) (v := written two.final)
    (by rw [one.published.pc, two.published.pc, pc])
  simp only [Success.finish, one.body_public two p call other log, publish, jump,
    p.leave layout one.leaving two.leaving]


end Discv5.DeriveKeys.RISCV64
