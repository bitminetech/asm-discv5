import Proofs.Discv5DeriveKeysX86_64LocalGrants

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

structure Wrapper (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop extends Resources layout s a where
  image : loaded (chunks layout) s.rip s
  code : CodeAuthority (chunks layout) s.rip a
  targets : ∀ edge : Edge, canonical (s.rip + BitVec.ofInt 64 (edge.destinationOffset layout)) = true

theorem Wrapper.resident (w : Wrapper layout s a)
    (same : ∀ p, ¬ (stack s).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    loaded (chunks layout) s.rip t := by
  intro i bound
  have away : ¬ (stack s).Contains (s.rip + BitVec.ofNat 64 i) :=
    fun hit => w.code.separate _ (w.code.code i bound).2 (w.grants.stackWrite.write _ hit).2
  change UInt8.ofBitVec (t.mem.read (s.rip + BitVec.ofNat 64 i)) = _
  rw [← byteView_read, read8_of_cell _ (same _ away), byteView_read]
  exact w.image i bound

def callTrace (layout : LinkLayout) (edge : Edge) (t : Cpu) : List Event :=
  [(t.rip, edge.branch layout, [⟨true, t.regs.get .rsp - 8#64, 8⟩])]

def front (layout : LinkLayout) (s : Cpu) : List Event :=
  parentTrace entry s ++ callTrace layout .ecdh (opening s)

def dispatchTrace (layout : LinkLayout) (b : Setup) (t : Cpu) : List Event :=
  parentTrace b.code t ++ callTrace layout b.edge (b.prepare t)

theorem Wrapper.front (w : Wrapper layout s a) :
    LinkedReplay (family s.rip layout) a s (X86_64.front layout s) (ecdhEntry layout s (opening s)) := by
  have e := w.toAdmitted.opened
  have first := path_replay (entry_supported layout) (s := s) (by simp) w.image w.code
    (w.grants.entryData w.live) e.live
  exact first.append (Edge.ecdh.replay e.pc e.live
    (first.keeps_code ⟨w.code.code, w.code.separate⟩ w.image) w.code
      (w.grants.callData e.stack) (w.targets .ecdh))

theorem Wrapper.setup (w : Wrapper layout s a) (h : Active s t) (b : Setup)
    (pc : t.rip = s.rip + BitVec.ofNat 64 b.offset) :
    LinkedReplay (family s.rip layout) a t (dispatchTrace layout b t)
      (b.child layout s (b.prepare t)) := by
  have stage := h.stage w.toAdmitted b pc
  have first := path_replay (b.checked layout) pc (w.resident h.outside) w.code
    (w.grants.setupData b h) stage.active.live
  exact first.append (b.edge.replay stage.pc stage.active.live (w.resident stage.active.outside)
    w.code (w.grants.callData stage.active.stack) (w.targets b.edge))

end Discv5.DeriveKeys.X86_64
