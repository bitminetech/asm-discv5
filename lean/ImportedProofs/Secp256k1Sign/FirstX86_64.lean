import ImportedProofs.Secp256k1Sign.SignerReturnX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.IDVerify.X86_64.CallerABI (returnPC leave)
open Discv5.IDVerify.X86_64 (digestSetup)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Crypto.Keccak256 (byteLength)

/-- The outer return address lies in the caller's code, outside every
image executed by the wrapper on the SHA route. -/
structure ContinuationApart (base sha : Val) (layout : LinkLayout) (stop : Val) : Prop where
  wrapper : ¬ImagePC base (byteLength (chunks layout)) stop
  copy : ¬ImagePC (base - 0x1300#64) Discv5.Copy.Image.x86_64.length stop
  hash : ¬ImagePC (hashAddress layout base) Discv5.Hash.X86_64.extent stop
  shaCode : ¬ImagePC sha Crypto.X86_64.codeEnd stop
  signer : SignApart (signAddress base layout) stop

private theorem wrapper_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha stop : Val} {layout : LinkLayout} {authority : Authority} {tick : Nat}
    {s out : Cpu} {events : List Event}
    (apart : ContinuationApart base sha layout stop)
    (ran : LinkedSchedule (family base layout) authority env tick s events out) :
    ∀ e ∈ events, e.1 ≠ stop := by
  intro e seen eq
  obtain ⟨_, inImage⟩ := linked_pc ran e seen
  exact apart.wrapper (eq ▸ inImage)

private theorem copy_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha stop : Val} {layout : LinkLayout} {authority : Authority} {piece : Piece}
    {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (apart : ContinuationApart base sha layout stop)
    (report : CopyObserves env base layout authority piece tick next s out trace) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  obtain ⟨mem, body, setup, copy, rfl, _, _, _⟩ := report
  intro e seen eq
  rcases List.mem_append.mp seen with wrapperMember | child
  · obtain ⟨event, listed, rfl⟩ := List.mem_map.mp wrapperMember
    exact wrapper_earliest apart setup event listed eq
  · obtain ⟨event, listed, rfl⟩ := List.mem_map.mp child
    have pc := copy_pc copy event listed
    have atCopy : (piece.edge.enter layout base (execute piece.setup s)).rip = base - 0x1300#64 := by
      cases piece <;> change base + BitVec.ofInt 64 (-0x1300) = base - 0x1300#64 <;> bv_omega
    exact apart.copy (eq ▸ (atCopy ▸ pc))

theorem hash_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha keccak stop : Val} {layout : LinkLayout} {authority : Authority}
    {shaWord keccakWord : UInt32} {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (apart : ContinuationApart base sha layout stop)
    {digest : List Event}
    (report : TimedDigest env base layout authority sha keccak shaWord keccakWord tick next s out digest)
    (selected : (Edge.digest.enter layout base (execute digestSetup s)).regs.get .rcx = 0#64)
    (eqTrace : trace = linkedTrace (hashCallerTrace layout s ++ digest)) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  subst trace
  obtain ⟨_, _, _, _, setup, body, _, rfl, _⟩ := report
  obtain ⟨_, _, _, prepared, _, beforeChild, child, suffix⟩ := body.witness
  intro e seen eq
  obtain ⟨event, listed, rfl⟩ := List.mem_map.mp seen
  simp only [Discv5.Hash.X86_64.allEvents, List.mem_append] at listed
  rcases listed with wrapper | (first | middle) | last
  · exact wrapper_earliest apart setup event wrapper eq
  · exact apart.hash (eq ▸ hash_local_pc beforeChild event first)
  · cases child with
    | sha _ ran => exact apart.shaCode (eq ▸ sha_pc ran event middle)
    | keccak nonSHA _ => exact nonSHA (prepared.choice.trans selected)
  · exact apart.hash (eq ▸ hash_local_pc suffix event last)


theorem CopyReport.earliest {outer : BorrowScope} {env : Environment outer}
    {sha stop : Val} {layout : LinkLayout} {authority : Authority} {tick tf : Nat}
    {s before : Cpu} {trace : List InstructionObservation}
    (report : CopyReport env layout authority tick tf s before trace)
    (apart : ContinuationApart s.rip sha layout stop) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,rfl,_⟩ := report
  intro e hit
  simp only [List.mem_append] at hit
  rcases hit with ((h|h)|h)|h
  · exact copy_earliest apart a e h
  · exact copy_earliest apart b e h
  · exact copy_earliest apart c e h
  · exact copy_earliest apart d e h

theorem Execution.first {outer : BorrowScope} {env : Environment outer}
    {sha keccak : Val} {layout : LinkLayout} {a b : Authority} {shaWord keccakWord : UInt32}
    {tick : Nat} {s final : Cpu} {events : List InstructionObservation}
    (run : Execution env layout a b sha keccak shaWord keccakWord tick s final events)
    (apart : ContinuationApart s.rip sha layout (returnPC s)) :
    ∀ e ∈ events, e.pc ≠ returnPC s := by
  obtain ⟨tf,before,prior,next,copies,digest,child,body,out,report,timed,issue,sign,ret,rfl⟩ := run.steps
  have selected : (Edge.digest.enter layout s.rip (execute digestSetup before)).regs.get .rcx = 0#64 := by
    obtain ⟨_,_,_,_,setup,_⟩ := timed
    have live : before.ms = none := by
      cases setup with
      | step live _ _ _ _ _ => exact live
    exact (Discv5.IDVerify.X86_64.digest_setup_effect before live).selector
  intro e hit
  simp only [fullTrace,List.mem_append] at hit
  rcases hit with (((h|h)|h)|h)|h
  · exact report.earliest apart e h
  · exact hash_earliest apart timed selected rfl e h
  · obtain ⟨event,seen,rfl⟩ := List.mem_map.mp h
    exact wrapper_earliest apart issue event seen
  · obtain ⟨event,seen,rfl⟩ := List.mem_map.mp h
    exact apart.signer.earliest sign event seen
  · obtain ⟨event,seen,rfl⟩ := List.mem_map.mp h
    exact wrapper_earliest apart ret event seen

end Discv5.IDSign.X86_64
