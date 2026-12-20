import ImportedProofs.Secp256k1Sign.RecordChangeActiveX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

structure PublishSite (initial t : Cpu) (live : Address → Prop)
    (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.rip = initial.rip - BitVec.ofNat 64 (distance .emit)
  link : t.mem.readSize .q t.regs.rsp = initial.rip + 126
  arg : t.regs.rdi = initial.regs.rdi
  stack : t.regs.rsp = initial.regs.rsp - 56 - 8
  running : t.ms = none
  header : Change.Header (byteView t.mem).read64 (t.regs.rdi) (rootPtr initial) buffer capacity used
  forward : t.flags.df = false
  loaded : Retained live initial.mem.read t.mem.read

def publishCall (y : Cpu) :=
  toEmit (checked (execute RecordBuild.X86_64.leave y))

open Crypto.Poly1305.X86_64 (move move_effect)

private theorem forward_emit (s : Cpu) (base : Address) (pc : s.rip = base + 118)
    (run : s.ms = none) (target : canonical (base - BitVec.ofNat 64 (distance .emit)) = true) :
    (toEmit s).flags.df = s.flags.df := by
  have ip : (step (move .rdi .r15) s).rip = base + BitVec.ofNat 64 (site .emit) := by
    rw [move_effect _ _ _ run]
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc];rfl
  have ok : (step (move .rdi .r15) s).ms = none := by rw [move_effect _ _ _ run];exact run
  rw [toEmit,call_effect .emit base _ ok ip target,move_effect _ _ _ run];rfl

theorem AtBuild.output {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (ok : route x req a.key = .published)
    (ctx : Change.Context live (s.regs.rdi) buffer)
    (header : Change.Header (byteView s.mem).read64 (s.regs.rdi) (rootPtr s) buffer capacity used)
    (sub : ∀ q, live q → keep q)
    (target : canonical (s.rip - BitVec.ofNat 64 (distance .emit)) = true)
    (failPC : canonical (s.rip + 128) = true)
    (apart : ∀ i < 2096, 8 ≤ (rootPtr s + BitVec.ofNat 64 i - (s.regs.rsp - 56 - 8)).toNat)
    (push : ∀ q, keep q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat) :
    let u := publishCall y
    AtEmit s u x req a.key (window a.cpu.mem.read (a.cpu.regs.r12)) buffer capacity used ∧
    PublishSite s u live buffer capacity used ∧
    Retained keep t.mem.read u.mem.read := by
  have call := h.reach
  have ordered := h.prepared.ordered
  have valid := h.prepared.valid
  obtain ⟨atCall,bytes⟩ := Rejoined.at_emit call run ordered valid ok ctx header
    h.site.loaded (fun q hq => h.held q (sub q hq)) target failPC apart (fun q hq => push q (sub q hq))
  rcases Resume.branch (req := req) (Rejoined.resumed run) ordered valid call.data.room
    (Rejoined.status run) with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  have root := (Rejoined.root run).trans call.root
  have top := (Rejoined.stack run).trans call.stack
  have live := (Rejoined.platform run).1
  obtain ⟨_,_,_,_,_,mem,_⟩ := successful_build (req := req) (Rejoined.pc run) live zero target failPC
    (by rw [root,top];exact apart) (Rejoined.resumed run)
  have direction : (execute RecordBuild.X86_64.leave y).flags.df = false :=
    (congrArg (fun z => z.2.2.2.2) (Rejoined.platform run).2).trans a.loans.resources.before.forward
  obtain ⟨ip,active,_,_,df⟩ := status_effect _ true s.rip live (Rejoined.pc run) failPC
  rw [if_pos zero] at ip
  have forward := (forward_emit _ _ ip active target).trans (df.trans direction)
  refine ⟨atCall,⟨atCall.ip,atCall.link,atCall.arg,atCall.stack,atCall.live,atCall.header,forward,bytes⟩,?_⟩
  · rw [publishCall,checked,mem]
    refine (h.stable.trans (build_retains run h.held)).trans ?_
    intro q hq
    exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (by rw [top];exact push q hq)

end Discv5.RecordChange.X86_64
