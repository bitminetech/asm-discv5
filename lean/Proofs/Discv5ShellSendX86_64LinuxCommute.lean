import Proofs.Discv5ShellSendX86_64LinuxAmbient
import Proofs.Discv5ShellSendX86_64LinuxPeerMemory

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)

set_option maxRecDepth 4000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

def ReadOutside (a : Val) (access : Discv5.Action.X86_64.Access) : Prop :=
  ∀ p n, access.read = some (p, n) → ∀ i < n, a ≠ p + BitVec.ofNat 64 i

def WriteOutside (a : Val) (access : Discv5.Action.X86_64.Access) : Prop :=
  ∀ p n, access.write = some (p, n) → ∀ i < n, a ≠ p + BitVec.ofNat 64 i

theorem patch_user (i : Site) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧ step instr (patch s a byte) = patch (step instr s) a byte := by
  rcases i with ⟨n, bound⟩
  change n < 46 at bound
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe s _).read = some (p,k)) :
        (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    simp [observe, memoryOperand, leaOp, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      memoryOperand, leaOp, patch, Mem.readSize, Mem.writeSize, Size.bytes, read, write]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)

theorem patch_child_instruction (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8) (bs : List UInt8)
    (decoded : Discv5.ShellSockaddr.X86_64.decode bs = some instr) (live : s.ms = none)
    (rd : ReadOutside a (Discv5.ShellSockaddr.X86_64.observe s instr))
    (wr : WriteOutside a (Discv5.ShellSockaddr.X86_64.observe s instr)) :
    Discv5.ShellSockaddr.X86_64.observe (patch s a byte) instr = Discv5.ShellSockaddr.X86_64.observe s instr ∧
    step instr (patch s a byte) = patch (step instr s) a byte := by
  unfold Discv5.ShellSockaddr.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (Discv5.ShellSockaddr.X86_64.observe s _).read = some (p,k)) :
        (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (Discv5.ShellSockaddr.X86_64.observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    simp [Discv5.ShellSockaddr.X86_64.observe, Discv5.ShellSockaddr.X86_64.memory, Ea.addr, Ea.offset,
      Regs.get, Size.bytes] at read write
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellSockaddr.X86_64.cmp, Discv5.ShellSockaddr.X86_64.branch, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength, patch,
      Mem.readSize, Mem.writeSize, Size.bytes, read, write]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)

  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

theorem peer_read {g : Grants} {initial : Cpu} {action : Action} {a : Val} {region : Region} {obs}
    (peer : Peer g initial action a) (grant : AccessGranted g initial action region obs) :
    ReadOutside a obs := by
  intro p n eq i fit same
  exact peer.2.2.1 (same ▸ (grant.2.1 p n eq i fit).1)

theorem peer_write {g : Grants} {initial : Cpu} {action : Action} {a : Val} {region : Region} {obs}
    (peer : Peer g initial action a) (grant : AccessGranted g initial action region obs) :
    WriteOutside a obs := by
  intro p n eq i fit same
  exact peer.2.2.2.1 (same ▸ (grant.2.2 p n eq i fit).1)

theorem commute_child {g : Grants} {initial s t : Cpu} {action : Action} {a stop : Val} {events}
    (byte : BitVec 8) (peer : Peer g initial action a) (valid : (childText initial.rip).Valid)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase initial.rip) stop s events t)
    (allowed : ∀ obs ∈ events, AccessGranted g initial action (childText initial.rip) obs) :
    Discv5.ShellSockaddr.X86_64.Completed .linux (childBase initial.rip) stop
      (patch s a byte) events (patch t a byte) := by
  induction run with
  | returned stopped => exact .returned stopped
  | @next s t instr events live running fetched rest ih =>
    have grant := allowed _ (List.mem_cons_self ..)
    have same : Discv5.ShellSockaddr.X86_64.fetch .linux (childBase initial.rip) (patch s a byte) =
        some instr := (patch_child_fetch peer valid).trans fetched
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, stepEq⟩ := patch_child_instruction s instr a byte _ fetched live
        (peer_read peer grant) (peer_write peer grant)
      have tail := ih (fun o member => allowed o (List.mem_cons_of_mem _ member))
      rw [← stepEq] at tail
      have run := Discv5.ShellSockaddr.X86_64.Completed.next (s := patch s a byte) live running same tail
      rwa [obs] at run
    · cases fetched

theorem commute_child_segment {g : Grants} {initial s t : Cpu} {action : Action} {a : Val} {events}
    (byte : BitVec 8) (peer : Peer g initial action a) (valid : (childText initial.rip).Valid)
    (run : ChildSegment initial s events t)
    (allowed : ∀ obs ∈ events, AccessGranted g initial action (childText initial.rip) obs) :
    ChildSegment initial
      (patch s a byte) events (patch t a byte) := by
  induction run with
  | nil => exact .nil _
  | @next s t instr events live running fetched rest ih =>
    have grant := allowed _ (List.mem_cons_self ..)
    have same : Discv5.ShellSockaddr.X86_64.fetch .linux (childBase initial.rip) (patch s a byte) =
        some instr := (patch_child_fetch peer valid).trans fetched
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, stepEq⟩ := patch_child_instruction s instr a byte _ fetched live
        (peer_read peer grant) (peer_write peer grant)
      have tail := ih (fun o member => allowed o (List.mem_cons_of_mem _ member))
      rw [← stepEq] at tail
      have run := Discv5.ShellSockaddr.X86_64.Segment.next (s := patch s a byte) live running same tail
      rwa [obs] at run
    · cases fetched

theorem Replay.commute {g : Grants} {table socket action c} {initial s t : Cpu}
    {a : Val} {trace effects} (byte : BitVec 8) (peer : Peer g initial action a)
    (entry : Entry g table socket action initial)
    (run : Replay c initial.rip (continuation initial) s trace effects t)
    (allowed : ∀ obs ∈ trace, Granted g initial table socket action obs) :
    Replay c initial.rip (continuation initial) (patch s a byte) trace effects (patch t a byte) := by
  induction run with
  | done => exact .done _
  | @ordinary s t u trace effects i instr live running pc bytes decoded retired tail ih =>
    have grant : AccessGranted g initial action (text initial.rip) (observe s instr) :=
      allowed _ (List.mem_cons_self ..)
    have canonical := bytes ▸ decoded
    obtain ⟨obs, stepEq⟩ := patch_user i s instr a byte canonical live (peer_read peer grant) (peer_write peer grant)
    have fetchEq : fetch (patch s a byte) (width i) = fetch s (width i) :=
      patch_fetch peer (fun j fit => pc.symm ▸ slot_byte entry i j fit)
    have ret : step instr (patch s a byte) = patch t a byte := stepEq.trans (congrArg (fun v => patch v a byte) retired)
    have run := Replay.ordinary (s := patch s a byte) i instr live running pc (fetchEq.trans bytes)
      (by rw [fetchEq]; exact decoded) ret
      (ih (fun o member => allowed o (List.mem_cons_of_mem _ member)))
    rwa [obs] at run
  | child pc running completed tail ih =>
    have child := commute_child byte peer entry.childCodeValid completed (fun obs inside =>
      allowed (.child obs) (List.mem_append_left _ (List.mem_map_of_mem inside)))
    exact .child pc running child (ih (fun o member => allowed o (List.mem_append_right _ member)))
  | @syscall s u trace effects live running pc bytes decoded tail ih =>
    have grant : SendGranted g initial table socket action s.rip (arguments s) :=
      allowed _ (List.mem_cons_self ..)
    have fetchEq : fetch (patch s a byte) 2 = fetch s 2 :=
      patch_fetch peer (fun j fit => (grant.1 j fit).1)
    have dataRead : ∀ j < s.regs.rdx.toNat, a ≠ s.regs.rsi + BitVec.ofNat 64 j :=
      fun j fit same => peer.2.2.1 (.inr (.inr (.inr (same ▸ (grant.2.2.2.2.2.2.2.2.1 j fit).1))))
    have destRead : ∀ j < s.regs.r9.toNat, a ≠ s.regs.r8 + BitVec.ofNat 64 j :=
      fun j fit same => peer.2.2.1 (.inl (same ▸ (grant.2.2.2.2.2.2.2.2.2 j fit).1))
    have effectEq : transferred c (patch s a byte) = transferred c s := by
      simp only [transferred, arguments, patch, patch_readBytes _ _ _ _ _ dataRead,
        patch_readBytes _ _ _ _ _ destRead]
    have next : Replay c initial.rip (continuation initial) (completeSend c (patch s a byte)) trace effects (patch u a byte) :=
      ih (fun o member => allowed o (List.mem_cons_of_mem _ member))
    have run := Replay.syscall (s := patch s a byte) live running pc (fetchEq.trans bytes)
      (by rw [fetchEq]; exact decoded) next
    rwa [effectEq] at run

theorem caller_concurrency : CallerConcurrency := by
  intro g table socket action c s mid t before after first later initial ready head tail stop
  have final : Finished c s t (before ++ after) (first ++ later) := ⟨head.append tail, stop⟩
  have checked := complete initial ready final
  have allow := grants_of_form initial checked.form
  exact ⟨fun a byte peer =>
    ⟨head.commute byte peer initial (fun o member => allow o (List.mem_append_left _ member)),
      tail.commute byte peer initial (fun o member => allow o (List.mem_append_right _ member))⟩,
    fun _ _ peer => (delivered initial checked).peer peer⟩

theorem child_concurrency : ChildConcurrency := by
  intro g table socket action c s start mid finish t callerBefore callerAfter childBefore childAfter first later
    initial ready pre entered running firstPath nextPath returned post stop
  have childDone := (firstPath.append nextPath).finish returned
  have childAndAfter := Replay.child entered running childDone post
  let all := callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter
  have final : Finished c s t all (first ++ later) := by
    refine ⟨?_, stop⟩
    simpa only [all, List.append_assoc] using pre.append childAndAfter
  have checked := complete initial ready final
  have allowed := grants_of_form initial checked.form
  have leftAllowed : ∀ o ∈ callerBefore, Granted g s table socket action o :=
    fun o member => allowed o (List.mem_append_left _ (List.mem_append_left _ member))
  have rightAllowed : ∀ o ∈ callerAfter, Granted g s table socket action o :=
    fun o member => allowed o (List.mem_append_right _ member)
  have childAllowed (o) (inside : o ∈ childBefore ++ childAfter) :
      AccessGranted g s action (childText s.rip) o :=
    allowed (.child o) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem inside)))
  refine ⟨?_, fun _ _ peer => (delivered initial checked).peer peer⟩
  intro a byte peer
  exact ⟨pre.commute byte peer initial leftAllowed,
    commute_child_segment byte peer initial.childCodeValid firstPath
      (fun o member => childAllowed o (List.mem_append_left _ member)),
    commute_child_segment byte peer initial.childCodeValid nextPath
      (fun o member => childAllowed o (List.mem_append_right _ member)),
    post.commute byte peer initial rightAllowed⟩

theorem concurrency_proof : requirements.concurrency := ⟨caller_concurrency, child_concurrency⟩

end Discv5.ShellSend.X86_64.Linux
