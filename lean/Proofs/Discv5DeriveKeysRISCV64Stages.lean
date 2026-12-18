import Proofs.Discv5DeriveKeysRISCV64Invocation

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

def Log.move (log : Log) (layout : LinkLayout) (piece : Piece) (s t : CPU)
    (ev : List Discv5.Copy.RISCV64.Access) :=
  (log.join (.setup layout s t (copySetup piece))).join (.copy ev)

theorem Invocation.transfer (c : Invocation layout) {env : c.Environment}
    (atStart : Reached env tick log t) (active : Active c.cpu t) (piece : Piece)
    (start : t.pc = c.cpu.pc + BitVec.ofNat 64 (copySetup piece).offset)
    (cursor : Cursor c.cpu t piece) :
    ∃ v events, Transfer layout piece c.cpu t v events ∧
      Reached env tick (log.move layout piece c.cpu t events) v := by
  obtain ⟨stage, ready⟩ := active.copyReady c.wrapper.toAdmitted piece start cursor
  have site := ready.site c.wrapper.geometry layout
  obtain ⟨m, before, live⟩ := c.prepared atStart active (copySetup piece) start
  have mapping := c.copies.mapping piece
  obtain ⟨v, out, events, native⟩ := site.invoke c.wrapper.geometry c.wrapper.copy live.view
    mapping (c.copies.user piece m live.system live.frame)
  obtain ⟨n, body, last⟩ := native.scheduled live (c.copies.access site live native) env
    (tick + (log.join (.setup layout c.cpu t (copySetup piece))).steps)
  exact ⟨v, events, ⟨⟨stage, ready, ready.resume c.wrapper.geometry native⟩,
    c.world.memory, c.place, m, out, mapping, live.view, native⟩, n, before.append body, last⟩

def Log.hash (log : Log) (layout : LinkLayout) (b : Setup) (s t : CPU)
    (events : List (List Access)) :=
  (log.join (.setup layout s t b)).join (.child events)

theorem Invocation.extract (c : Invocation layout) {env : c.Environment}
    (atStart : Reached env tick log t)
    (ready : ExtractReady c.cpu t (Setup.extract.prepare t) secret)
    (start : t.pc = c.cpu.pc + BitVec.ofNat 64 Setup.extract.offset) :
    ∃ v events, Extraction ((ready.dispatch c.wrapper.geometry layout).invocation
        c.wrapper.geometry c.wrapper.grants c.wrapper.hash.toHashImage c.wrapper.extractLink) v events ∧
      Extracted c.cpu v secret ∧ Reached env tick (log.hash layout .extract c.cpu t events) v := by
  have atCall := c.prepared atStart ready.source .extract start
  have site := ready.dispatch c.wrapper.geometry layout
  obtain ⟨v, events, run, derived⟩ :=
    site.invoke c.wrapper.geometry c.wrapper.grants c.wrapper.hash.toHashImage
      c.wrapper.extractLink ready.length ready.answer
  exact ⟨v, events, run, derived, atCall.more (fun _ live => digest_run run.run
    (c.wrapper.hash.shaAt site.outside site.progress) c.digest live env _)⟩

theorem Invocation.expand (c : Invocation layout) {env : c.Environment}
    (atStart : Reached env tick log t)
    (ready : ExpandReady c.cpu t (Setup.expand.prepare t) secret)
    (start : t.pc = c.cpu.pc + BitVec.ofNat 64 Setup.expand.offset) :
    ∃ v events, Expansion ((ready.dispatch c.wrapper.geometry layout).invocation
        c.wrapper.geometry c.wrapper.grants c.wrapper.hash c.wrapper.expandLink) v events ∧
      Reached env tick (log.hash layout .expand c.cpu t events) v := by
  have atCall := c.prepared atStart ready.source .expand start
  have site := ready.dispatch c.wrapper.geometry layout
  obtain ⟨v, events, run⟩ := expand_execution
    (site.call c.wrapper.geometry c.wrapper.grants c.wrapper.hash c.wrapper.expandLink)
  exact ⟨v, events, run, atCall.more (fun _ live => digest_run run.run
    (c.wrapper.hash.shaAt site.outside site.progress) c.digest live env _)⟩


end Discv5.DeriveKeys.RISCV64
