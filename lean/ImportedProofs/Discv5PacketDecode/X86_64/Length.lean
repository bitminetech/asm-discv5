import ImportedProofs.Discv5PacketDecode.X86_64.Prefix

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline

def lengthPath (s : Cpu) : List (Nat × Instr) :=
  [(30, minimumLength), (34, branchTooShort)] ++
    if s.regs.r14.toNat < 63 then [] else [(40, maximumLength), (47, branchTooLong)]

private theorem run_lengthPath (s : Cpu) : runLinear ((lengthPath s).map Prod.snd) s = sizeGuard s := by
  by_cases short : s.regs.r14.toNat < 63 <;> simp [lengthPath, sizeGuard, short, runLinear]

def lengthEvents (base : Val) (size : Nat) : List Crypto.X86_64.Event :=
  [(base + 30#64, minimumLength, []), (base + 34#64, branchTooShort, [])] ++
    if size < 63 then [] else [(base + 40#64, maximumLength, []), (base + 47#64, branchTooLong, [])]

theorem Entry.length_runs {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (atGuard : s.rip = p.wrapper + 30#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (sizeGuard s) ∧
      trace = lengthEvents p.wrapper s.regs.r14.toNat := by
  have rejectOK : canonical (p.wrapper + 736#64) = true := (entry.code_at (offset := 736) (by decide)).1
  have compared := cmp_state s 63 4 live
  change step minimumLength s = _ at compared
  have live1 : (step minimumLength s).ms = none := by rw [compared]; exact live
  have pc1 : (step minimumLength s).rip = p.wrapper + 34#64 := by
    simp [compared, atGuard, BitVec.add_assoc]
  have allow : canonical ((step minimumLength s).rip + 6#64 + 696#64) = true := by
    simpa [pc1, BitVec.add_assoc] using rejectOK
  have tested := branch_state (step minimumLength s) live1 .b 696 allow
  change step branchTooShort (step minimumLength s) = _ at tested
  have carry : Cc.b.eval (step minimumLength s).flags = decide (s.regs.r14.toNat < 63) := by
    rw [compared]
    exact carry64 _ _ _
  have low : ReadyStep p initial packet.size 30 minimumLength s := by
    exact .empty atGuard (by decide +kernel) (by decide +kernel) (by decide +kernel)
      guard_decodes.1 live rfl
  have branch : ReadyStep p initial packet.size 34 branchTooShort (step minimumLength s) := by
    exact .empty pc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      guard_decodes.2.1 live1 rfl
  have path : ReadyPath p initial packet.size (lengthPath s) s := by
    unfold lengthPath
    simp only [List.cons_append, List.nil_append, ReadyPath]
    refine ⟨low, branch, ?_⟩
    split
    · exact True.intro
    · rename_i notShort
      let next := step branchTooShort (step minimumLength s)
      have first : next = {step minimumLength s with rip := p.wrapper + 40#64} := by
        change step branchTooShort (step minimumLength s) = _
        rw [tested, carry]
        simp [notShort, pc1, BitVec.add_assoc]
      have nextLive : next.ms = none := by rw [first]; exact live1
      have nextPc : next.rip = p.wrapper + 40#64 := congrArg Cpu.rip first
      have maximum := cmp_state next 1280 7 nextLive
      change step maximumLength next = _ at maximum
      have maxPc : (step maximumLength next).rip = p.wrapper + 47#64 := by
        simp [maximum, nextPc, BitVec.add_assoc]
      have maxLive : (step maximumLength next).ms = none := by rw [maximum]; exact nextLive
      exact ⟨.empty nextPc (by decide +kernel) (by decide +kernel) (by decide +kernel)
          guard_decodes.2.2.1 nextLive rfl,
        .empty maxPc (by decide +kernel) (by decide +kernel) (by decide +kernel)
          guard_decodes.2.2.2 maxLive rfl, True.intro⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  refine ⟨trace, run_lengthPath s ▸ ran.replay, ran.events_eq.trans ?_⟩
  have noMin (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state minimumLength = some [] := rfl
  have noMax (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state maximumLength = some [] := rfl
  have noShort (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state branchTooShort = some [] := rfl
  have noLong (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state branchTooLong = some [] := rfl
  by_cases short : s.regs.r14.toNat < 63
  · simp only [lengthPath, lengthEvents, if_pos short, List.append_nil, List.map_cons, List.map_nil,
      linearEvents, atGuard, pc1, noMin, noShort, Option.getD_some]
  · let state := step branchTooShort (step minimumLength s)
    have stayed : state = {step minimumLength s with rip := p.wrapper + 40#64} := by
      change step branchTooShort (step minimumLength s) = _
      rw [tested, carry]
      simp [short, pc1, BitVec.add_assoc]
    have nextLive : state.ms = none := by rw [stayed]; exact live1
    have nextPC : state.rip = p.wrapper + 40#64 := congrArg Cpu.rip stayed
    have atLong : (step maximumLength state).rip = p.wrapper + 47#64 := by
      have eq := cmp_state state 1280 7 nextLive
      change step maximumLength state = _ at eq
      simp [eq, nextPC, BitVec.add_assoc]
    simp only [lengthPath, lengthEvents, if_neg short, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, linearEvents, atGuard, pc1, noMin, noShort, noMax, noLong,
      Option.getD_some]
    change [(p.wrapper + 30#64, minimumLength, []), (p.wrapper + 34#64, branchTooShort, []),
      (state.rip, maximumLength, []), ((step maximumLength state).rip, branchTooLong, [])] = _
    rw [nextPC, atLong]

end Discv5.PacketDecode.X86_64
