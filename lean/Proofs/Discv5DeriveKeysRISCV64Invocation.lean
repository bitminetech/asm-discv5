import Proofs.Discv5DeriveKeysRISCV64CopySchedule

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

structure Invocation (layout : LinkLayout) where
  world : World
  wrapper : Wrapper layout world.initial
  place : Discv5.Copy.RISCV64.Placement
  copies : CopyHost world place
  digest : DigestWindow (hmacBase layout world.initial) world.initial
  padding : world.initial.mem.canExec (ecdhBase layout world.initial) (byteLength instructions + 2) = true

abbrev Invocation.cpu (c : Invocation layout) := c.world.initial
abbrev Invocation.Environment (c : Invocation layout) := c.world.Environment

def Reached (env : w.Environment) (tick : Nat) (log : Log) (s : CPU) : Prop :=
  ∃ n, Run env tick w.entered log n ∧ Live w n s

variable {log : Log}

theorem Reached.more (atStart : Reached env tick log s) {next : Log}
    (part : ∀ m, Live w m s → ∃ n, Run env (tick + log.steps) m next n ∧ Live w n t) :
    Reached env tick (log.join next) t := by
  obtain ⟨_, prefixRun, first⟩ := atStart
  obtain ⟨_, path, last⟩ := part _ first
  exact ⟨_, prefixRun.append path, last⟩

theorem Reached.block (atStart : Reached env tick log s) {code : List Site}
    (path : LogicalLocalPath layout base s code t) :
    Reached env tick (log.join (.block s code)) t :=
  atStart.more (fun _ live => path.run live env _)

def Log.start (layout : LinkLayout) (s : CPU) (es : List (List Access)) :=
  ((Log.block s (entryPrefix layout)).join (.branch .ecdh layout s.pc)).join (.child es)

theorem Invocation.opened (c : Invocation layout) (call : AtReturn layout c.cpu t xs)
    (env : c.Environment) (tick : Nat) : Reached env tick (.start layout c.cpu xs) t := by
  have path := c.wrapper.entryPath
  have openingRun : Reached env tick (.block c.cpu (entryPrefix layout)) (opening c.cpu) :=
    path.run c.world.live env tick
  have pc : (opening c.cpu).pc = c.cpu.pc + BitVec.ofNat 64 (Edge.ecdh.site layout).offset := by
    rw [c.wrapper.opened.pc]
    cases layout <;> rfl
  have entered : Reached env tick
      ((Log.block c.cpu (entryPrefix layout)).join (.branch .ecdh layout c.cpu.pc))
      (ecdhEntry layout c.cpu (opening c.cpu)) :=
    openingRun.more (fun _ live => Edge.ecdh.run (path.preserve.2 c.wrapper.image) pc
      (c.wrapper.targets .ecdh) live env _)
  have cert := call.run.certified call.entry (.start call.entry.entry call.entry.text)
  apply entered.more
  intro m live
  apply key_run _ live
  apply cert
  rw [(c.wrapper.opened.dispatch c.wrapper.geometry layout).pc]
  exact (allPerm_eq_of_perm (fun p => (live.rights p).symm) _ _ _).trans c.padding

def Log.setup (layout : LinkLayout) (s t : CPU) (b : Setup) : Log :=
  (Log.block t (b.block layout)).join (.branch b.edge layout s.pc)

variable {c : Invocation layout}

theorem Invocation.prepared (c : Invocation layout) {env : c.Environment}
    (atStart : Reached env tick log t) (active : Active c.cpu t) (b : Setup)
    (start : t.pc = c.cpu.pc + BitVec.ofNat 64 b.offset) :
    Reached env tick (log.join (.setup layout c.cpu t b)) (b.child layout c.cpu (b.prepare t)) := by
  have stage := active.stage c.wrapper.toAdmitted b start
  have path := c.wrapper.setupPath active b start
  have pc : (b.prepare t).pc = c.cpu.pc + BitVec.ofNat 64 (b.edge.site layout).offset := by
    rw [stage.pc]
    cases b <;> cases layout <;> rfl
  apply atStart.more
  intro m live
  obtain ⟨ready, localRun, here⟩ := path.run live env (tick + log.steps)
  obtain ⟨_, branch, last⟩ := b.edge.run (c.wrapper.loaded stage.active.progress stage.active.outside)
    pc (c.wrapper.targets b.edge) here env (tick + log.steps + (Log.block t (b.block layout)).steps)
  exact ⟨_, localRun.append branch, last⟩


end Discv5.DeriveKeys.RISCV64
