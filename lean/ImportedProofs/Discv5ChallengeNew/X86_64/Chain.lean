import ImportedProofs.Discv5ChallengeNew.X86_64.Arguments
import ImportedProofs.Discv5ChallengeNew.X86_64.ChildReturn
import ImportedProofs.Discv5ChallengeNew.X86_64.LookupReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.ReturnReplay

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

inductive Chunk where
  | wrapper (events : List Event)
  | copy (site : CopySite) (events : List Copy.X86_64.Observation)
  | draw (site : DrawSite) (events : List Event)
  | find (events : List NodeFind.X86_64.Access)
  | store (events : List StoreBE.X86_64.Observation)

def Chunk.cycles : Chunk → Nat
  | .wrapper events | .draw _ events => events.length
  | .copy _ events => events.length
  | .find events => events.length
  | .store events => events.length

inductive NativeChunk (s : Cpu) (sha : Val) (d : UInt32) (a : Authority) : Cpu → Chunk → Cpu → Prop
  | wrapper : wrapperFrames s sha u t events → NativeChunk s sha d a u (.wrapper events) t
  | copy : CopyCall site s u → Copy.X86_64.Completed u t events → NativeChunk s sha d a u (.copy site events) t
  | draw : RandomCall site s u → Random.X86_64.Completed (randomBase s.rip) sha d a u t events →
      NativeChunk s sha d a u (.draw site events) t
  | find : FindCall s u → NodeFind.X86_64.Completed u t events → NativeChunk s sha d a u (.find events) t
  | store : StoreCall s u → u.flags.df = false → StoreBE.X86_64.Call (storeBase s.rip) u t events →
      NativeChunk s sha d a u (.store events) t

inductive NativeChain (s : Cpu) (sha : Val) (d : UInt32) (a : Authority) : Cpu → List Chunk → Cpu → Prop
  | done : NativeChain s sha d a u [] u
  | next : NativeChunk s sha d a u e v → NativeChain s sha d a v trace t → NativeChain s sha d a u (e :: trace) t

theorem NativeChain.append {s u v t : Cpu} {sha d a first last} (head : NativeChain s sha d a u first v)
    (tail : NativeChain s sha d a v last t) : NativeChain s sha d a u (first ++ last) t := by
  induction head with
  | done => exact tail
  | next one _ ih => exact .next one (ih tail)

theorem NativeChain.finish {s u v : Cpu} {sha d a first c} (head : NativeChain s sha d a s first u)
    (tail : NativeChunk s sha d a u c v) : NativeChain s sha d a s (first ++ [c]) v :=
  head.append (.next tail .done)

theorem NativeChain.retrace {s u v : Cpu} {sha d a old new} (path : NativeChain s sha d a u old v)
    (same : old = new) : NativeChain s sha d a u new v := same ▸ path

structure Execution (s : Cpu) (sha : Val) (d : UInt32) (a : Authority) (t : Cpu) where
  sender : Cpu
  endpoint : Cpu
  iv : Cpu
  protocol : Cpu
  nonce : Cpu
  idNonce : Cpu
  found : Cpu
  stored : Cpu
  senderTrace : List Copy.X86_64.Observation
  endpointTrace : List Copy.X86_64.Observation
  ivTrace : List Event
  protocolTrace : List Copy.X86_64.Observation
  nonceTrace : List Copy.X86_64.Observation
  idNonceTrace : List Event
  findTrace : List NodeFind.X86_64.Access
  storeTrace : List StoreBE.X86_64.Observation
  senderCall : CopyCall .sender s (enterChild (executeLinear prologue s) (copyBase s.rip))
  senderRun : Copy.X86_64.Completed (enterChild (executeLinear prologue s) (copyBase s.rip)) sender senderTrace
  senderPlacement : WrapperPlacement (s := s) sha sender 48
  senderWork : KeptWork s sender
  endpointCall : CopyCall .endpoint s (enterChild (executeLinear secondCopy sender) (copyBase s.rip))
  endpointRun : Copy.X86_64.Completed (enterChild (executeLinear secondCopy sender) (copyBase s.rip))
    endpoint endpointTrace
  endpointPlacement : WrapperPlacement (s := s) sha endpoint 66
  endpointWork : KeptWork s endpoint
  ivCall : RandomCall .iv s (enterChild (executeLinear prepareDraw endpoint) (randomBase s.rip))
  ivRun : Random.X86_64.Completed (randomBase s.rip) sha d a
    (enterChild (executeLinear prepareDraw endpoint) (randomBase s.rip)) iv ivTrace
  ivPlacement : WrapperPlacement (s := s) sha iv 94
  ivWork : KeptWork s iv
  protocolCall : CopyCall .protocol s (enterChild (executeLinear protocolCopy iv) (copyBase s.rip))
  protocolRun : Copy.X86_64.Completed (enterChild (executeLinear protocolCopy iv) (copyBase s.rip))
    protocol protocolTrace
  protocolPlacement : WrapperPlacement (s := s) sha protocol 115
  protocolWork : KeptWork s protocol
  protocolEnd : protocol.regs.rax = challenge s + 94#64
  nonceCall : CopyCall .nonce s (enterChild (executeLinear nonceCopy protocol) (copyBase s.rip))
  nonceRun : Copy.X86_64.Completed (enterChild (executeLinear nonceCopy protocol) (copyBase s.rip))
    nonce nonceTrace
  noncePlacement : WrapperPlacement (s := s) sha nonce 144
  nonceWork : KeptWork s nonce
  nonceEnd : nonce.regs.rax = challenge s + 109#64
  idNonceCall : RandomCall .idNonce s (enterChild (executeLinear secondDraw nonce) (randomBase s.rip))
  idNonceRun : Random.X86_64.Completed (randomBase s.rip) sha d a
    (enterChild (executeLinear secondDraw nonce) (randomBase s.rip)) idNonce idNonceTrace
  idNoncePlacement : WrapperPlacement (s := s) sha idNonce 171
  idNonceWork : KeptWork s idNonce
  idNonceBP : idNonce.regs.rbp = challenge s + 111#64
  findCall : FindCall s (enterChild (executeLinear findNode idNonce) (nodeFindBase s.rip))
  findRun : NodeFind.X86_64.Completed (enterChild (executeLinear findNode idNonce) (nodeFindBase s.rip))
    found findTrace
  findPlacement : WrapperPlacement (s := s) sha found 183
  findStack : found.regs.rsp = s.regs.rsp - 56#64
  foundBP : found.regs.rbp = challenge s + 111#64
  storeCall : StoreCall s (enterChild (executeLinear writeSequence (lookupSequence found)) (storeBase s.rip))
  storeRun : StoreBE.X86_64.Call (storeBase s.rip)
    (enterChild (executeLinear writeSequence (lookupSequence found)) (storeBase s.rip)) stored storeTrace
  storePlacement : WrapperPlacement (s := s) sha stored 209
  storedStack : stored.regs.rsp = s.regs.rsp - 56#64
  sequenceValue : (lookupSequence found).regs.rax = knownSequence (input s)
  sent : (executeLinear prepareDraw endpoint).mem.readSize .q (sentAddress s) = (input s).clock + 1#64
  finish : t = step returnInst (executeLinear restore stored)
  finalMemory : t.mem = stored.mem

def Execution.chunks {s t : Cpu} {sha d a} (run : Execution s sha d a t) : List Chunk :=
  [.wrapper (prologueEvents s), .wrapper ((Child.copy .sender).events s), .copy .sender run.senderTrace,
   .wrapper (Plain.events s.rip CopySite.sender.resume endpointBlock), .wrapper ((Child.copy .endpoint).events s),
   .copy .endpoint run.endpointTrace, .wrapper (clockEvents s), .wrapper ((Child.draw .iv).events s),
   .draw .iv run.ivTrace, .wrapper (Plain.events s.rip DrawSite.iv.resume protocolBlock),
   .wrapper ((Child.copy .protocol).events s), .copy .protocol run.protocolTrace, .wrapper (nonceEvents s),
   .wrapper ((Child.copy .nonce).events s), .copy .nonce run.nonceTrace, .wrapper (idNonceEvents s),
   .wrapper ((Child.draw .idNonce).events s), .draw .idNonce run.idNonceTrace,
   .wrapper (Plain.events s.rip DrawSite.idNonce.resume findBlock), .wrapper (Child.find.events s), .find run.findTrace,
   .wrapper (lookupEvents s), .wrapper (Plain.events s.rip 192 sequenceBlock), .wrapper (Child.store.events s),
   .store run.storeTrace, .wrapper (returnEvents s)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
theorem execution_exists {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    ∃ t, ∃ run : Execution s sha d a t, NativeChain s sha d a s run.chunks t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ Frame s t.mem := by
  let before := executeLinear prologue s
  let u := enterChild before (copyBase s.rip)
  obtain ⟨head, edge, sender⟩ := prologue_call entry
  have begun : NativeChain s sha d a s
      [.wrapper (prologueEvents s), .wrapper ((Child.copy .sender).events s)] u := .next (.wrapper head) (.next (.wrapper edge) .done)
  obtain ⟨afterSender, _, sent, sentAt, sentStack, sentKept⟩ := copy_finishes entry sender
  have started := begun.finish (.copy sender sent)
  have senderWork := copy_keeps_work (site := .sender) (first_work entry) sentStack sentKept
  obtain ⟨setupEndpoint, endpointAt⟩ := Plain.precise_block entry endpointBlock sentAt (by decide +kernel)
  obtain ⟨endpointWork, endpointArgs⟩ := endpoint_arguments sentAt.live senderWork
  obtain ⟨endpointEdge, endpointGrant, endpoint⟩ := Child.boundary (.copy .endpoint) entry
    endpointAt endpointWork.stack endpointArgs
  obtain ⟨afterEndpoint, _, endpointRun, copiedAt, copiedStack, copiedKept⟩ := copy_finishes entry endpoint
  have copied := ((started.finish (.wrapper setupEndpoint)).finish (.wrapper ⟨endpointEdge, endpointGrant⟩)).finish
    (.copy endpoint endpointRun)
  have copiedWork := copy_keeps_work (site := .endpoint) endpointWork copiedStack copiedKept
  obtain ⟨prepIV, ivAt, exactTime⟩ := clock_replay entry copiedAt copiedWork.scratchReg copiedWork.slot
  obtain ⟨ivWork, ivArgs⟩ := draw_arguments_with_work copiedAt.live copiedWork
  obtain ⟨ivEdge, ivGrant, iv⟩ := Child.boundary (.draw .iv) entry ivAt ivWork.stack ivArgs
  obtain ⟨afterIV, _, ivRun, drawnAt, drawnStack, ivAbi, _⟩ := random_finishes entry iv
  have drawn := ((copied.finish (.wrapper prepIV)).finish (.wrapper ⟨ivEdge, ivGrant⟩)).finish (.draw iv ivRun)
  have drawnWork := (random_keeps_work (site := .iv) ivWork drawnStack ivAbi).1
  obtain ⟨setupProtocol, protocolAt⟩ := Plain.precise_block entry protocolBlock drawnAt (by decide +kernel)
  obtain ⟨protocolWork, protocolArgs⟩ := protocol_arguments drawnAt.live drawnWork drawnAt.pc
  obtain ⟨protocolEdge, protocolGrant, protocol⟩ := Child.boundary (.copy .protocol) entry
    protocolAt protocolWork.stack protocolArgs
  obtain ⟨afterProtocol, _, protocolRun, protocolReturned, protocolStack, protocolKept⟩ :=
    copy_finishes entry protocol
  have protocolDone := ((drawn.finish (.wrapper setupProtocol)).finish (.wrapper ⟨protocolEdge, protocolGrant⟩)).finish
    (.copy protocol protocolRun)
  have protocolDoneWork := copy_keeps_work (site := .protocol) protocolWork protocolStack protocolKept
  have protocolEnd : afterProtocol.regs.rax = challenge s + 94#64 := by
    simpa [CopySite.source, CopySite.destination, CopySite.offset, protocolBytes, part, writtenSlot,
      BitVec.add_assoc] using (copy_result entry protocol protocolRun).2.2
  obtain ⟨setupNonce, nonceAt⟩ := nonce_replay entry protocolReturned protocolEnd
  obtain ⟨nonceWork, nonceArgs⟩ := nonce_arguments protocolReturned.live protocolDoneWork protocolEnd
  obtain ⟨nonceEdge, nonceGrant, nonce⟩ := Child.boundary (.copy .nonce) entry nonceAt nonceWork.stack nonceArgs
  obtain ⟨afterNonce, _, nonceRun, nonceReturned, nonceStack, nonceKept⟩ := copy_finishes entry nonce
  have nonceDone := ((protocolDone.finish (.wrapper setupNonce)).finish (.wrapper ⟨nonceEdge, nonceGrant⟩)).finish
    (.copy nonce nonceRun)
  have nonceDoneWork := copy_keeps_work (site := .nonce) nonceWork nonceStack nonceKept
  have nonceEnd : afterNonce.regs.rax = challenge s + 109#64 := by
    simpa [CopySite.source, CopySite.destination, CopySite.offset, nonceBytes, part, writtenSlot,
      BitVec.add_assoc] using (copy_result entry nonce nonceRun).2.2
  obtain ⟨setupId, idAt⟩ := idNonce_replay entry nonceReturned nonceEnd
  obtain ⟨idWork, idArgs, authAddress⟩ := idNonce_arguments nonceReturned.live nonceDoneWork nonceEnd
  obtain ⟨idEdge, idGrant, idNonce⟩ := Child.boundary (.draw .idNonce) entry idAt idWork.stack idArgs
  obtain ⟨afterId, _, idRun, idReturned, idStack, idAbi, _⟩ := random_finishes entry idNonce
  have idDone := ((nonceDone.finish (.wrapper setupId)).finish (.wrapper ⟨idEdge, idGrant⟩)).finish
    (.draw idNonce idRun)
  obtain ⟨idDoneWork, idBp⟩ := random_keeps_work (site := .idNonce) idWork idStack idAbi
  obtain ⟨setupFind, findAt⟩ := Plain.precise_block entry findBlock idReturned (by decide +kernel)
  obtain ⟨findWork, findArgs, findBp⟩ := find_arguments idReturned.live idDoneWork
  obtain ⟨findEdge, findGrant, find⟩ := Child.boundary .find entry findAt findWork.stack findArgs
  obtain ⟨afterFind, _, findRun, findReturned, findStack, findAbi⟩ := find_finishes entry find
  have findDone := ((idDone.finish (.wrapper setupFind)).finish (.wrapper ⟨findEdge, findGrant⟩)).finish
    (.find find findRun)
  obtain ⟨lookup, sequenceAt, exactSequence⟩ := lookup_replay entry findReturned (find_result entry find findRun).2
  have foundBp : afterFind.regs.rbp = challenge s + 111#64 := by
    have preserved := findAbi.2.2.2.1
    exact preserved.trans (findBp.trans (idBp.trans authAddress))
  obtain ⟨lookupStack, lookupBp⟩ := lookup_stack_and_bp entry findReturned
  obtain ⟨setupStore, storeAt⟩ := Plain.precise_block entry sequenceBlock sequenceAt (by decide +kernel)
  obtain ⟨storeArgs, storeStack, _⟩ := sequence_arguments sequenceAt.live (lookupBp.trans foundBp)
  obtain ⟨storeEdge, storeGrant, store⟩ := Child.boundary .store entry storeAt
    (storeStack.trans (lookupStack.trans findStack)) storeArgs
  obtain ⟨afterStore, _, storeRun, storeReturned, returnedStack, _⟩ := store_finishes entry store storeAt.forward
  have stored := (((findDone.finish (.wrapper lookup)).finish (.wrapper setupStore)).finish
    (.wrapper ⟨storeEdge, storeGrant⟩)).finish (.store store storeAt.forward storeRun)
  obtain ⟨returned, pc, stack, live, mem⟩ := return_replay entry storeReturned returnedStack
  let run : Execution s sha d a (step returnInst (executeLinear restore afterStore)) := ⟨afterSender, afterEndpoint, afterIV, afterProtocol, afterNonce, afterId, afterFind, afterStore,
    _, _, _, _, _, _, _, _, sender, sent, sentAt, senderWork, endpoint, endpointRun, copiedAt, copiedWork,
    iv, ivRun, drawnAt, drawnWork, protocol, protocolRun, protocolReturned, protocolDoneWork, protocolEnd,
    nonce, nonceRun, nonceReturned, nonceDoneWork, nonceEnd, idNonce, idRun, idReturned, idDoneWork,
    idBp.trans authAddress, find, findRun, findReturned, findStack, foundBp, store, storeRun, storeReturned,
    returnedStack, exactSequence, exactTime, rfl, mem⟩
  have complete := stored.finish (.wrapper returned)
  have indexed : NativeChain s sha d a s run.chunks (step returnInst (executeLinear restore afterStore)) := by
    refine complete.retrace ?_
    unfold Execution.chunks
    dsimp only [run]
    simp only [List.cons_append, List.nil_append]
  exact ⟨_, run, indexed, pc, stack, live, mem ▸ storeReturned.frame⟩

end Discv5.ChallengeNew.X86_64
