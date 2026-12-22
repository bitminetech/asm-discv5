import ImportedProofs.Discv5OnHandshake.X86_64SignatureTail

namespace Discv5.IDVerify.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation)
open MessageDecrypt.X86_64 (noPeer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a b : Authority} {o p : BorrowScope} {base stop : Val} {s t u : Cpu}
  {m n i j : Nat} {layout : LinkLayout} {part : Piece} {xs ys : List InstructionObservation}

open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Hash.X86_64 (allEvents instructionBound)

theorem idle_reference {outer : BorrowScope}
    {base sha keccak : Val} {layout : LinkLayout} {caller hashAuthority verifyAuthority : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial : Cpu}
    (copies : CopiesLoader outer base layout caller initial)
    (hashCaller : HashCaller outer base layout caller sha keccak initial)
    (hashLoader : DigestLoader outer hashAuthority (hashAddress layout base) sha keccak
      (base + 0x82#64) shaWord keccakWord initial)
    (verifyCaller : VerifierCaller outer base layout caller initial)
    (verifyLoader : VerifierPlacement outer verifyAuthority base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial verifyAuthority initial.mem)
    (result : ResultPlacement initial) :
    ∃ final trace, ∀ {a b : Authority} {p : BorrowScope} {out obs},
      ObservedInvocation (noPeer p) base layout a b sha keccak shaWord keccakWord tick
        initial out obs → out = final ∧ obs = trace := by
  obtain ⟨td, tc, te, tf, domain, challenge, ephemeral, before, hashed, final, d, c, e, r, _,
    ⟨mem, body, held, owned, setup, digest, link, cost, access, verify⟩, _⟩ :=
      run_from_loader (env := noPeer outer) (tick := tick) copies hashCaller hashLoader verifyCaller verifyLoader resident result
  obtain ⟨dt, ds⟩ := d.reports copies.rights
  obtain ⟨ct, cs⟩ := c.reports copies.rights
  obtain ⟨et, es⟩ := e.reports copies.rights
  obtain ⟨rt, rs⟩ := r.reports copies.rights
  obtain ⟨vt, vs⟩ := verify.idle_trace
  let child := Edge.digest.enter layout base (execute digestSetup before)
  let all := allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 body
  let next := tf + (hashCallerTrace layout before).length + all.length
  let ht := linkedTrace (hashCallerTrace layout before ++ all)
  have hs : HashObserves (noPeer outer) base layout caller sha keccak shaWord keccakWord tf next before hashed ht := by
    refine ⟨mem, body, held, owned, setup, digest, link, rfl, ?_, ?_, ?_, access, ?_⟩
    · simp [next, ht, linkedTrace, Nat.add_assoc]
    · simpa only [ht, linkedTrace, List.length_append, List.length_map, Nat.add_le_add_iff_left] using cost
    · exact (digest_setup_effect before r.result.live).selector
    · apply linked_trace_access
      intro event h
      exact (List.mem_append.mp h).elim (linked_schedule_access setup copies.rights event) (access event)
  refine ⟨final,dt ++ ct ++ et ++ rt ++ ht ++ vt,?_⟩
  intro a b p out obs run
  obtain ⟨domain',challenge',ephemeral',before',hashed',td',tc',te',tf',tv',d',c',e',r',h',v',
    dRun,cRun,eRun,rRun,hRun,vRun,rfl⟩ := run.stages
  obtain ⟨rfl,rfl,rfl⟩ := ds.next_eq dRun
  obtain ⟨rfl,rfl,rfl⟩ := cs.next_eq cRun
  obtain ⟨rfl,rfl,rfl⟩ := es.next_eq eRun
  obtain ⟨rfl,rfl,rfl⟩ := rs.next_eq rRun
  obtain ⟨rfl,rfl⟩ := hs.idle_pair hRun
  obtain ⟨rfl,rfl⟩ := vs _ _ _ _ _ _ vRun
  exact ⟨rfl,rfl⟩

theorem Invocation.same_serial {other : Val}
    (x : Invocation layout base) (y : Invocation layout other) (eq : x.cpu = y.cpu)
    (left : x.Scheduled (noPeer x.outer) 0 xs t)
    (right : y.Scheduled (noPeer y.outer) 0 ys u) : t = u ∧ xs = ys := by
  have same := x.loader.copies.pc.symm.trans ((congrArg Cpu.rip eq).trans y.loader.copies.pc)
  subst other
  obtain ⟨_,_,unique⟩ := idle_reference (tick := 0) x.loader.copies x.loader.hashCaller
    x.loader.hashLoader x.loader.verifyCaller x.loader.verifyLoader x.loader.resident x.loader.result
  have path := right.1
  conv at path => arg -3; rw [← eq]
  obtain ⟨rfl,rfl⟩ := unique left.1
  obtain ⟨rfl,rfl⟩ := unique path
  exact ⟨rfl,rfl⟩

end Discv5.IDVerify.X86_64


namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem verify_segment {s t q j src ys addr} (x : IDVerify.X86_64.Invocation c.signature addr)
      (call : AtChild initial.rip l q .verify s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
      (reached : Reached i j src)
      (args : IDVerify.X86_64.SignatureArgs l j src x.cpu)
      (input : IDVerify.X86_64.inputs x.cpu = identity i j src)
      (entryState : x.cpu = s)
      (path : x.Scheduled (MessageDecrypt.X86_64.noPeer x.outer) 0 ys t)
      (limit : ys.length ≤ IDVerify.X86_64.instructionBudget)
      (safe : ∀ e ∈ ys, CallAccess x.outer (IDVerify.X86_64.InstructionObservation.access e)) :
    Segment c i [.child .verify] s t := by
  refine Block.single (.verify x entryState path) (.verify x call work state slot peer reached args input entryState path limit safe) ?_
  intro e v other
  cases other with
  | verify y start alt =>
    obtain ⟨rfl,rfl⟩ := x.same_serial y (entryState.trans start.symm) path alt
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.X86_64
