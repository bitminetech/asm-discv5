import ImportedProofs.Secp256k1Sign.RecordChangeOpeningX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAdvanceX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

open Crypto.HMACSHA256.X86_64 (savedBase)

structure SameCall (s u : Cpu) : Prop where
  pc : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  scratch : s.regs.rdi = u.regs.rdi
  root : rootPtr s = rootPtr u
  event : s.regs.rsi = u.regs.rsi

variable {s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry} {g k : Grants}

structure EntryRound (g : Grants) (s t v : Cpu) (x : Input) (e : EntrySet.Entry)
    (sk : Vector UInt8 32) (snapshot : List Copy.X86_64.Observation) (tr : List Event) : Prop where
  save : Saved s t snapshot
  start : AfterSave s t x (.entry e) sk
  entered : EntryRun g (toEntry t) (byteView s.mem) x (.entry e) sk (window t.mem.read (t.regs.r12))
  run : Completed (toEntry t) v tr
  returned : SetterReturn s.rip false t v
  decision : Decision x (.entry e) sk (stateAt (byteView s.mem) (rootPtr s)) (window t.mem.read (tmpPtr s))
    (toEntry t).mem.read v.mem.read (v.regs.rbp) (v.regs.rax)

private theorem entry_round {snapshot tr}
    (a : EntryLoan g s x e sk live) (save : Saved s t snapshot)
    (h : AfterSave s t x (.entry e) sk)
    (entered : EntryRun g (toEntry t) (byteView s.mem) x (.entry e) sk (window t.mem.read (t.regs.r12)))
    (run : Completed (toEntry t) v tr)
    (d : Decision x (.entry e) sk (stateAt (byteView s.mem) (stateAddress (toEntry t))) (window t.mem.read (t.regs.r12))
      (toEntry t).mem.read v.mem.read (stateAddress (toEntry t)) (v.regs.rax)) :
    EntryRound g s t v x e sk snapshot tr := by
  have tag : kind t ≠ 4#64 := by
    have evt := h.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  obtain ⟨ret,addr⟩ := entry_returned t s.rip h.pc h.regs.1 tag a.fall a.target entered.entry run
  refine ⟨save,h,entered,run,ret,?_⟩
  rw [addr,h.regs.2.2.2.2.2] at d
  rw [← h.regs.2.2.2.2.1,← ret.pointers.root]
  exact d

theorem entry_rounds (eq : SameCall s u)
    (a : EntryLoan g s x e sk live)
    (b : EntryLoan k u x e other keep) :
    ∃ t v out last snapshot tr,
      EntryRound g s t out x e sk snapshot tr ∧
      EntryRound k u v last x e other snapshot tr ∧
      tr.length ≤ 6500 ∧ out.regs.rax = last.regs.rax := by
  obtain ⟨t,v,snapshot,left,right⟩ := save_pair a.save b.save eq.pc eq.stack eq.scratch eq.root
  obtain ⟨h,one,first⟩ := a.ready left
  obtain ⟨k,two,second⟩ := b.ready right
  have shape : EntryAccess.layout (toEntry t) = EntryAccess.layout (toEntry v) := by
    rw [one,two,entrySite,entrySite,eq.pc,eq.stack,eq.root,eq.event]
  obtain ⟨out,last,tr,l,r,bound,status,d1,d2⟩ := entry_runs first second shape
  exact ⟨t,v,out,last,snapshot,tr,entry_round a left h first l d1,
    entry_round b right k second r d2,bound,status⟩

structure EndpointRound (g : Grants) (s t v : Cpu) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (snapshot : List Copy.X86_64.Observation) (tr : List SetEndpoint.X86_64.Event) : Prop where
  save : Saved s t snapshot
  start : AfterSave s t x req sk
  entered : EndpointRun g (toEndpoint t) (byteView s.mem) x req sk (window t.mem.read (t.regs.r12))
  run : SetEndpoint.X86_64.Completed g (toEndpoint t) v tr
  returned : SetterReturn s.rip true t v
  decision : Decision x req sk (stateAt (byteView s.mem) (rootPtr s)) (window t.mem.read (tmpPtr s))
    (toEndpoint t).mem.read v.mem.read (v.regs.rbp) (v.regs.rax)

private theorem endpoint_round {snapshot tr}
    (a : EndpointLoan g s x req sk live) (save : Saved s t snapshot)
    (h : AfterSave s t x req sk)
    (entered : EndpointRun g (toEndpoint t) (byteView s.mem) x req sk (window t.mem.read (t.regs.r12)))
    (run : SetEndpoint.X86_64.Completed g (toEndpoint t) v tr)
    (d : Decision x req sk (stateAt (byteView s.mem) (stateAddress (toEndpoint t))) (window t.mem.read (t.regs.r12))
      (toEndpoint t).mem.read v.mem.read (stateAddress (toEndpoint t)) (v.regs.rax)) :
    EndpointRound g s t v x req sk snapshot tr := by
  have tag : kind t = 4#64 := by
    have evt := h.event
    have endpoint := a.endpoint
    cases evt with
    | entry => contradiction
    | endpoint tag => exact tag
  obtain ⟨ret,addr⟩ := endpoint_returned t s.rip h.pc h.regs.1 tag a.fall a.target entered.entry run
  refine ⟨save,h,entered,run,ret,?_⟩
  rw [addr,h.regs.2.2.2.2.2] at d
  rw [← h.regs.2.2.2.2.1,← ret.pointers.root]
  exact d

theorem endpoint_rounds (eq : SameCall s u)
    (a : EndpointLoan g s x req sk live)
    (b : EndpointLoan k u x req other keep) :
    ∃ t v out last snapshot tr,
      EndpointRound g s t out x req sk snapshot tr ∧
      EndpointRound k u v last x req other snapshot tr ∧
      tr.length ≤ 13200 ∧ out.regs.rax = last.regs.rax := by
  obtain ⟨t,v,snapshot,left,right⟩ := save_pair a.save b.save eq.pc eq.stack eq.scratch eq.root
  obtain ⟨h,one,hh,first⟩ := a.ready left
  obtain ⟨k,two,kk,second⟩ := b.ready right
  have shape : EndpointAccess.layout (toEndpoint t) = EndpointAccess.layout (toEndpoint v) := by
    rw [one,two,endpointSite,endpointSite,eq.pc,eq.stack,eq.root,eq.event]
  have headerEq := Prod.mk.inj (hh.trans kk.symm)
  obtain ⟨out,last,tr,l,r,bound,status,d1,d2⟩ := endpoint_runs first second shape headerEq.1 headerEq.2
  exact ⟨t,v,out,last,snapshot,tr,endpoint_round a left h first l d1,
    endpoint_round b right k second r d2,bound,status⟩

end Discv5.RecordChange.X86_64
