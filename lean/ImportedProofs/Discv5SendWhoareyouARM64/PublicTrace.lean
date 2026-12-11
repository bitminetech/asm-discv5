import ImportedProofs.Discv5SendWhoareyouARM64.PublicInputs
import ImportedProofs.Discv5SendWhoareyouARM64.PublicReplay

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.AES128CTR.ARM64
open Discv5.Copy.ARM64 (PublicEq destination source size continuation kept)

set_option maxRecDepth 8192

private theorem no_registers {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    PublicRegisters [] s t := ⟨pc, sp, by simp⟩

private theorem header_public {s t : State} {copy : Address} (h : SamePublic s t) :
    PublicEq (called (headerPrepared s) copy) (called (headerPrepared t) copy) := by
  obtain ⟨pc, _, sp, ret, dst, src, count, _⟩ := header_args s copy
  obtain ⟨pc', _, sp', ret', dst', src', count', _⟩ := header_args t copy
  exact ⟨pc.trans pc'.symm, by rw [dst, dst', h.scratch], by rw [src, src', h.slot],
    count.trans count'.symm, by rw [sp, sp', h.sp], by rw [ret, ret', h.pc]⟩

private theorem mask_layout {s : State} {mid : Boundaries} {ctr : Address}
    (h : HeaderArguments s mid.afterHeader) :
    let m := mid.mask ctr
    m.pc = CtrRoutine.wrapper.address ctr ∧ m.sp = s.sp - 96#64 ∧ m.readReg64 .lr = s.pc + 128#64 ∧
      m.readReg64 .x0 = s.readReg64 .x1 ∧ m.readReg64 .x1 = s.readReg64 .x1 + 72#64 ∧
      m.readReg64 .x2 = maskInput (s.readReg64 .x0) ∧ m.readReg64 .x3 = maskOutput (s.readReg64 .x0) := by
  dsimp only [Boundaries.mask]
  obtain ⟨pc, _, sp, _, ret, key, iv, input, output⟩ := mask_args mid.afterHeader (CtrRoutine.wrapper.address ctr)
  exact ⟨pc, sp.trans h.sp, by change continuation (called (maskPrepared mid.afterHeader) (CtrRoutine.wrapper.address ctr)) = _; rw [ret, h.pc, BitVec.add_assoc]; rfl,
    key.trans h.slotPtr, by rw [iv, h.slotPtr], input.trans h.inputPtr, output.trans h.outputPtr⟩

private theorem aes_public {s t u v : State} {copy ctr send : Address} {calls : CallWords} {actual : Nat}
    {left right : Challenge} {a b : Transcript} {x y : Boundaries} (same : SamePublic s t)
    (entry : Entry s copy ctr send calls left actual)
    (l : Executes s u copy ctr send calls a x) (r : Executes t v copy ctr send calls b y)
    (la : PhaseFacts s ctr left a x) (ra : PhaseFacts t ctr right b y) : a.aes = b.aes := by
  obtain ⟨first, firstCPU, firstReady⟩ := la.aesEntry
  obtain ⟨second, secondCPU, secondReady⟩ := ra.aesEntry
  obtain ⟨lpc, lsp, lr, lk, li, lp, lo⟩ := mask_layout (ctr := ctr) la.header
  obtain ⟨rpc, rsp, rr, rk, ri, rp, ro⟩ := mask_layout (ctr := ctr) ra.header
  have registers : PublicRegisters [0, 1, 2, 3, 30] (x.mask ctr) (y.mask ctr) := by
    refine ⟨lpc.trans rpc.symm, by rw [lsp, rsp, same.sp], ?_⟩
    intro g used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · change (x.mask ctr).readReg64 .x0 = (y.mask ctr).readReg64 .x0; rw [lk, rk, same.slot]
    · change (x.mask ctr).readReg64 .x1 = (y.mask ctr).readReg64 .x1; rw [li, ri, same.slot]
    · change (x.mask ctr).readReg64 .x2 = (y.mask ctr).readReg64 .x2; rw [lp, rp, same.scratch]
    · change (x.mask ctr).readReg64 .x3 = (y.mask ctr).readReg64 .x3; rw [lo, ro, same.scratch]
    · change (x.mask ctr).readReg64 .lr = (y.mask ctr).readReg64 .lr; rw [lr, rr, same.pc]
  have sameTrace := firstReady.public_events secondReady (by simpa only [firstCPU, secondCPU] using registers)
  obtain ⟨lout, lCanonical, lExit⟩ := firstReady.canonical_events
  obtain ⟨rout, rCanonical, rExit⟩ := secondReady.canonical_events
  rw [firstCPU] at lCanonical lExit
  rw [secondCPU] at rCanonical rExit
  rw [lr] at lExit
  rw [rr] at rExit
  have leftEq := (ctr_unique l.aes lCanonical l.aesReturn lExit entry.prep.maskResumeOutside).2
  have rightEq := (ctr_unique r.aes rCanonical r.aesReturn rExit (by simpa only [same.pc] using entry.prep.maskResumeOutside)).2
  rw [← firstCPU] at leftEq
  rw [← secondCPU] at rightEq
  exact leftEq.trans (sameTrace.trans rightEq.symm)

private theorem iv_public {s t : State} {x y : Boundaries} {copy : Address} {left right : Challenge}
    (same : SamePublic s t) (l : MaskExit s x.afterMask left) (r : MaskExit t y.afterMask right) :
    PublicEq (called (ivPrepared x.afterMask) copy) (called (ivPrepared y.afterMask) copy) := by
  obtain ⟨pc, _, sp, ret, dst, src, count, _⟩ := iv_args x.afterMask copy
  obtain ⟨pc', _, sp', ret', dst', src', count', _⟩ := iv_args y.afterMask copy
  exact ⟨pc.trans pc'.symm, by rw [dst, dst', l.scratchPtr, r.scratchPtr, same.scratch],
    by rw [src, src', l.slotPtr, r.slotPtr, same.slot], count.trans count'.symm,
    by rw [sp, sp', l.sp, r.sp, same.sp], by rw [ret, ret', l.pc, r.pc, same.pc]⟩

private theorem packet_public {s t u v : State} {x y : Boundaries} {copy ctr send : Address} {calls : CallWords}
    {a b : Transcript} {actual : Nat} {left right : Challenge}
    (h : SamePublic s t) (l : Executes s u copy ctr send calls a x) (r : Executes t v copy ctr send calls b y)
    (le : CallsAdmitted s copy send actual x) (re : CallsAdmitted t copy send actual y)
    (lx : MaskExit s x.afterMask left) (rx : MaskExit t y.afterMask right) :
    PublicEq (called (maskedPrepared x.afterIV) copy) (called (maskedPrepared y.afterIV) copy) ∧
      x.afterIV.pc = y.afterIV.pc ∧ x.afterIV.sp = y.afterIV.sp := by
  let li := called (ivPrepared x.afterMask) copy
  let ri := called (ivPrepared y.afterMask) copy
  have inputs := iv_public (copy := copy) h lx rx
  have checked := _root_.ARM64.discv5_copy.equal
  have la := checked.abi li x.afterIV a.ivCopy le.iv l.ivCopy
  have ra := checked.abi ri y.afterIV b.ivCopy re.iv r.ivCopy
  have pc := la.1.trans (inputs.ret.trans ra.1.symm)
  have sp : x.afterIV.sp = y.afterIV.sp :=
    (congrArg State.sp la.2).trans (inputs.sp.trans (congrArg State.sp ra.2).symm)
  have dstL := (checked.reference li x.afterIV a.ivCopy le.iv l.ivCopy).1
  have dstR := (checked.reference ri y.afterIV b.ivCopy re.iv r.ivCopy).1
  have ld : x.afterIV.readReg64 .x21 = maskOutput (s.readReg64 .x0) :=
    (copy_kept li x.afterIV la.2 (r := 21#5) (by decide)).trans ((iv_args x.afterMask copy).2.2.2.2.2.2.2.2.2.2.1.trans lx.maskPtr)
  have rd : y.afterIV.readReg64 .x21 = maskOutput (t.readReg64 .x0) :=
    (copy_kept ri y.afterIV ra.2 (r := 21#5) (by decide)).trans ((iv_args y.afterMask copy).2.2.2.2.2.2.2.2.2.2.1.trans rx.maskPtr)
  obtain ⟨cl, _, spl, _, retl, dl, sl, nl, _⟩ := masked_args x.afterIV copy
  obtain ⟨cr, _, spr, _, retr, dr, sr, nr, _⟩ := masked_args y.afterIV copy
  refine ⟨⟨cl.trans cr.symm, ?_, by rw [sl, sr, ld, rd, h.scratch],
    nl.trans nr.symm, by rw [spl, spr, sp], by rw [retl, retr, pc]⟩, pc, sp⟩
  rw [dl, dr, dstL, dstR, inputs.dst, inputs.length]

private theorem queue_public {s t l r : State} {send : Address} {actual : Nat} {a b : Challenge}
    (same : SamePublic s t) (left : QueueArguments s l send a) (right : QueueArguments t r send b)
    (loans : QueueLoan s actual) (loans' : QueueLoan t actual) :
    Discv5.SendPacket.ARM64.SamePublic l r := by
  obtain ⟨lb, lc, lu⟩ := queue_fields left loans
  obtain ⟨rb, rc, ru⟩ := queue_fields right loans'
  have length : Discv5.SendPacket.ARM64.packetLength l = Discv5.SendPacket.ARM64.packetLength r := by
    change (l.mem.read64 (packetList (l.readReg64 .x0) + 16#64)).toNat =
      (r.mem.read64 (packetList (r.readReg64 .x0) + 16#64)).toNat
    rw [left.scratchPtr, right.scratchPtr, left.packetCount, right.packetCount]
  exact ⟨left.targetPC.trans right.targetPC.symm, by rw [left.sp, right.sp, same.sp],
    by change l.readReg64 .lr = r.readReg64 .lr; rw [left.returnPC, right.returnPC, same.pc],
    by change l.readReg64 .x0 = r.readReg64 .x0; rw [left.scratchPtr, right.scratchPtr, same.scratch],
    length, by change l.readReg64 .x1 = r.readReg64 .x1; rw [left.endpointPtr, right.endpointPtr, same.slot],
    by unfold Discv5.Action.ARM64.scratchField; rw [left.scratchPtr, right.scratchPtr, same.scratch],
    lb.trans (same.buffer.trans rb.symm), lc.trans (same.capacity.trans rc.symm), lu.trans (same.used.trans ru.symm)⟩

theorem execution_public_trace {s t u v : State} {copy ctr send : Address} {calls : CallWords} {actual : Nat}
    {left right : Challenge} {a b : Transcript} {x y : Boundaries} (same : SamePublic s t)
    (entry : Entry s copy ctr send calls left actual) (other : Entry t copy ctr send calls right actual)
    (run : Executes s u copy ctr send calls a x) (run' : Executes t v copy ctr send calls b y)
    (le : CallsAdmitted s copy send actual x) (re : CallsAdmitted t copy send actual y)
    (la : PhaseFacts s ctr left a x) (ra : PhaseFacts t ctr right b y)
    (lABI : SavedABI s u) (rABI : SavedABI t v) : a = b := by
  have rp : program calls s.pc = program calls t.pc := congrArg (program calls) same.pc
  have runH := run'.headerSetup
  rw [← rp] at runH
  obtain ⟨headEq, hPC, hSP⟩ := prologue_public run.headerSetup runH entry.prep.stackLoan
    other.prep.stackLoan same.pc same.sp same.scratch same.slot
  have hBL := run'.headerBL
  rw [← rp, ← same.pc] at hBL
  have hCallEq := bl_public run.headerBL hBL hPC hSP
  have hCopyEq := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ le.header re.header
    (header_public same) run.headerCopy run'.headerCopy).1
  have mSetup := run'.maskSetup
  rw [← rp] at mSetup
  have maskPublic : PublicRegisters [] x.afterHeader y.afterHeader := no_registers (by rw [la.header.pc, ra.header.pc, same.pc]) (by rw [la.header.sp, ra.header.sp, same.sp])
  obtain ⟨mSetupEq, mPC, mSP⟩ := fragment_public run.maskSetup mSetup maskPublic (by decide) (by decide)
  have mBL := run'.maskBL
  rw [← rp, ← same.pc] at mBL
  have mCallEq := bl_public run.maskBL mBL mPC mSP
  have mEq := aes_public same entry run run' la ra
  have iSetup := run'.ivSetup
  rw [← rp] at iSetup
  have ivKnown : PublicRegisters [28] x.afterMask y.afterMask := by
    refine ⟨by rw [la.mask.pc, ra.mask.pc, same.pc], by rw [la.mask.sp, ra.mask.sp, same.sp], ?_⟩
    intro g hit
    rw [List.mem_singleton] at hit
    subst g
    change x.afterMask.readReg64 .x28 = y.afterMask.readReg64 .x28
    rw [la.mask.scratchPtr, ra.mask.scratchPtr, same.scratch]
  obtain ⟨iSetupEq, iPC, iSP⟩ := fragment_public run.ivSetup iSetup ivKnown (by decide) (by decide)
  have iBL := run'.ivBL
  rw [← rp, ← same.pc] at iBL
  have iCallEq := bl_public run.ivBL iBL iPC iSP
  have iCopyEq := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ le.iv re.iv
    (iv_public same la.mask ra.mask) run.ivCopy run'.ivCopy).1
  obtain ⟨packetKnown, pStartPC, pStartSP⟩ := packet_public same run run' le re la.mask ra.mask
  have pSetup := run'.packetSetup
  rw [← rp] at pSetup
  obtain ⟨pSetupEq, pPC, pSP⟩ := fragment_public run.packetSetup pSetup (no_registers pStartPC pStartSP) (by decide) (by decide)
  have pBL := run'.packetBL
  rw [← rp, ← same.pc] at pBL
  have pCallEq := bl_public run.packetBL pBL pPC pSP
  have pCopyEq := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ le.packet re.packet packetKnown
    run.packetCopy run'.packetCopy).1
  have sSetup := run'.sendSetup
  rw [← rp] at sSetup
  have sendKnown : PublicRegisters [] x.afterPacket y.afterPacket := no_registers (by rw [la.packet.pc, ra.packet.pc, same.pc]) (by rw [la.packet.sp, ra.packet.sp, same.sp])
  obtain ⟨sSetupEq, sPC, sSP⟩ := fragment_public run.sendSetup sSetup sendKnown (by decide) (by decide)
  have sBL := run'.sendBL
  rw [← rp, ← same.pc] at sBL
  have sCallEq := bl_public run.sendBL sBL sPC sSP
  have q := queueArgs (target := send) la.packet
  have q' := queueArgs (target := send) ra.packet
  have checked := _root_.ARM64.discv5_send_packet.equal
  have sEq := checked.publicTrace actual _ _ _ _ _ _ le.queue re.queue (queue_public same q q' entry.queue other.queue) run.send run'.send
  have qPC : x.queued.pc = y.queued.pc := by
    rw [(checked.abi actual _ _ _ le.queue run.send).2.1, (checked.abi actual _ _ _ re.queue run'.send).2.1]
    change (called (sendPrepared x.afterPacket) send).readReg64 .lr = (called (sendPrepared y.afterPacket) send).readReg64 .lr
    rw [q.returnPC, q'.returnPC, same.pc]
  have qSP : x.queued.sp = y.queued.sp := by rw [la.restore.stack, ra.restore.stack, same.sp]
  have restore := run'.restore
  have returned := run'.returnStep
  rw [← rp] at restore returned
  have finalPC : u.pc = v.pc := lABI.1.trans (same.returnPC.trans rABI.1.symm)
  obtain ⟨restoreEq, returnEq⟩ := epilogue_public run.restore restore run.returnStep returned la.restore ra.restore qPC qSP finalPC
  cases a
  cases b
  congr 1

end Discv5.SendWhoareyou.ARM64
