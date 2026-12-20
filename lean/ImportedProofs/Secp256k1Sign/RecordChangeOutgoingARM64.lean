import ImportedProofs.Secp256k1Sign.RecordChangeActiveARM64

import ImportedProofs.Secp256k1Sign.RecordChangeReborrowARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

structure PublishSite (initial t : State) (live : Address → Prop)
    (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.pc = initial.pc - BitVec.ofNat 64 (distance .emit)
  link : t.readReg64 .lr = initial.pc + 152
  arg : t.readReg64 .x0 = initial.readReg64 .x0
  stack : t.sp = initial.sp - 96
  running : t.status = .Running
  header : Change.Header t.mem.read64 (t.readReg64 .x0) (rootPtr initial) buffer capacity used
  loaded : Retained live initial.mem.read8 t.mem.read8

def publishCall (y : State) :=
  toEmit (checked (runDecoded RecordBuild.ARM64.leave y))

theorem AtBuild.output {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (ok : route x req a.key = .published)
    (ctx : Change.Context live (s.readReg64 .x0) buffer)
    (header : Change.Header s.mem.read64 (s.readReg64 .x0) (rootPtr s) buffer capacity used)
    (sub : ∀ q, live q → keep q) :
    let u := publishCall y
    AtEmit s u x req a.key (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) buffer capacity used ∧
    PublishSite s u live buffer capacity used ∧
    AccessFrame (reborrow a) s.mem u.mem ∧
    Retained keep t.mem.read8 u.mem.read8 := by
  have call := h.reach
  have ordered := h.prepared.ordered
  have valid := h.prepared.valid
  obtain ⟨atCall,bytes⟩ := Rejoined.at_emit call run ordered valid ok ctx header
    h.site.loaded (fun q hq => h.held q (sub q hq))
  rcases Resume.branch (req := req) (Rejoined.resumed run) ordered valid call.data.room
    (Rejoined.status run) with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  obtain ⟨_,_,_,_,_,mem,_⟩ := successful_build (req := req) (Rejoined.pc run) zero (Rejoined.resumed run)
  refine ⟨atCall,⟨atCall.ip,atCall.link,atCall.arg,atCall.stack,atCall.live,atCall.header,bytes⟩,?_,?_⟩
  · rw [publishCall,checked,mem];exact h.emit_rights run
  · rw [publishCall,checked,mem]
    exact h.stable.trans (build_retains run h.held)

end Discv5.RecordChange.ARM64
