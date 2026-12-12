import Proofs.Discv5ShellSendX86_64MacOSPermissions
import Proofs.Discv5ShellSendX86_64MacOSAmbient
import Proofs.Discv5ShellSendX86_64LinuxCommute

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (frame actionRegion patch patchMemory patch_outside patch_readN
  patch_writeN patch_readBytes ReadOutside WriteOutside)
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def Peer (api : APIs) (g : Discv5.Zero.X86_64.Grants) (s : Cpu) (act : Action) (a : Val) : Prop :=
  ¬ (wrapperCode s.rip).Contains a ∧ ¬ (childCode s.rip).Contains a ∧
    ¬ ReadableAt api s act a ∧ ¬ mayWrite api s a ∧ g.writable a ∧ canonical a = true

private theorem observe_shared (s : Cpu) (instr : Instr) (h : readsIndirectTarget instr = false) :
    observe s instr = Linux.observe s instr := by
  obtain ⟨op, len⟩ := instr
  cases op <;> try rfl
  case mov sz dst src =>
    cases dst <;> cases src <;> try simp [observe, Linux.observe]
    rename_i r high address
    cases high <;> rfl
  case bin k sz dst src => cases k <;> cases dst <;> cases src <;> rfl
  case call target =>
    cases target <;> try rfl
    case indirect operand => cases operand <;> first | rfl | cases h
  case jmp target =>
    cases target <;> try rfl
    case indirect operand => cases operand <;> first | rfl | cases h

theorem patch_user (i : WrapperSite) (s : Cpu) (a : Val) (byte : BitVec 8)
    (live : s.ms = none) (rd : ReadOutside a (observe s (siteInstr i)))
    (wr : WriteOutside a (observe s (siteInstr i))) :
    observe (patch s a byte) (siteInstr i) = observe s (siteInstr i) ∧
      step (siteInstr i) (patch s a byte) = patch (step (siteInstr i) s) a byte := by
  rcases instruction_cases i with ⟨same, direct⟩ | other
  · rw [observe_shared _ _ direct] at rd wr ⊢
    rw [observe_shared _ _ direct]
    exact Linux.patch_user (sharedSite i) s (siteInstr i) a byte same live rd wr
  · obtain ⟨op, member, same⟩ := List.any_eq_true.mp other
    have sameInstruction : siteInstr i = op := of_decide_eq_true same
    rw [sameInstruction] at rd wr ⊢
    simp only [distinctInstructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at rd wr ⊢
    all_goals
      refine ⟨rfl, ?_⟩
      have read (p k) (eq : (observe s _).read = some (p,k)) :
          (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
        patch_readN _ _ _ _ _ (rd p k eq)
      have write (p k) (eq : (observe s _).write = some (p,k)) (v : Val) :
          (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
        patch_writeN _ _ _ _ _ _ (wr p k eq)
      simp [observe, importCall, callDisp, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
      simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip,
        Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get,
        Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
        patch, Mem.readSize, Mem.writeSize, Size.bytes, importCall, callDisp, read, write]
      <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)

private theorem peer_read {api g initial act a obs}
    (peer : Peer api g initial act a)
    (grant : ∀ p n, obs.read = some (p, n) → BytesGranted (ReadableAt api initial act) g.readable p n) :
    ReadOutside a obs :=
  fun p n eq i fit same => peer.2.2.1 (same ▸ (grant p n eq i fit).1)

private theorem peer_write {api g initial act a obs}
    (peer : Peer api g initial act a)
    (grant : ∀ p n, obs.write = some (p, n) → BytesGranted (mayWrite api initial) g.writable p n) :
    WriteOutside a obs :=
  fun p n eq i fit same => peer.2.2.2.1 (same ▸ (grant p n eq i fit).1)

private theorem patch_fetch {api g initial act a byte s} {site : Site}
    (peer : Peer api g initial act a)
    (inside : ∀ i < site.bytes.length, (wrapperCode initial.rip).Contains (s.rip + BitVec.ofNat 64 i)) :
    fetch (patch s a byte) site = fetch s site := by
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (fun eq => peer.1 (eq ▸ inside i (List.mem_range.mp member))))

private theorem patch_child_fetch {api g initial act a byte s}
    (peer : Peer api g initial act a) (valid : (childCode initial.rip).Valid) :
    Discv5.ShellSockaddr.X86_64.fetch .macos (childPC initial.rip) (patch s a byte) =
      Discv5.ShellSockaddr.X86_64.fetch .macos (childPC initial.rip) s := by
  have same : Discv5.ShellSockaddr.X86_64.memoryImage .macos (childPC initial.rip) (patchMemory s.mem a byte) =
      Discv5.ShellSockaddr.X86_64.memoryImage .macos (childPC initial.rip) s.mem := by
    apply List.map_congr_left
    intro i member
    exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (fun eq =>
      peer.2.1 (eq ▸ offset_in valid (List.mem_range.mp member))))
  simp only [Discv5.ShellSockaddr.X86_64.fetch, patch, same]

abbrev ChildSegment (s : Cpu) :=
  Discv5.ShellSockaddr.X86_64.Segment .macos (childPC s.rip) (s.rip + 81)

theorem commute_child {api g table socket initial act a s t events}
    (byte : BitVec 8) (peer : Peer api g initial act a) (valid : (childCode initial.rip).Valid)
    (run : ChildSegment initial s events t)
    (allowed : ∀ o ∈ events, Granted api g table socket initial act (.child o)) :
    ChildSegment initial (patch s a byte) events (patch t a byte) := by
  induction run with
  | nil => exact .nil _
  | @next s t instr events live running fetched _ ih =>
    have grant := allowed _ (List.mem_cons_self ..)
    have same := (patch_child_fetch (s := s) (byte := byte) peer valid).trans fetched
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, stepEq⟩ := Linux.patch_child_instruction s instr a byte _ fetched live
        (peer_read peer grant.2.1) (peer_write peer grant.2.2)
      have tail := ih (fun o member => allowed o (List.mem_cons_of_mem _ member))
      rw [← stepEq] at tail
      have run := Discv5.ShellSockaddr.X86_64.Segment.next (s := patch s a byte) live running same tail
      rwa [obs] at run
    · cases fetched

private theorem patch_stack {api g initial act a byte s}
    (peer : Peer api g initial act a) (stack : ReturnStack g initial s.regs.rsp) :
    (patch s a byte).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply patch_readN
  intro i fit same
  exact peer.2.2.2.1 (.inl (same ▸ (stack i fit).1))

private theorem patch_return_slot {api g initial act a byte s}
    (peer : Peer api g initial act a) (stack : ReturnStack g initial s.regs.rsp)
    (allowed : ReturnSlotPermitted g s) : ReturnSlotPermitted g (patch s a byte) := by
  have same := patch_stack (byte := byte) peer stack
  exact ⟨allowed.1, allowed.2.1, same.symm ▸ allowed.2.2⟩

private theorem patch_native_volatile {api g initial act a byte s} (v : Volatile)
    (peer : Peer api g initial act a) (stack : ReturnStack g initial s.regs.rsp) :
    v.finish (patch s a byte) = patch (v.finish s) a byte := by
  have load := patch_stack (byte := byte) peer stack
  simp only [Discv5.ShellNow.X86_64.MacOS.Completion.finish]
  change _ = _
  unfold patch at load ⊢
  dsimp only at load ⊢
  rw [load]

private theorem patch_request {api g table socket initial act a byte s}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp)) :
    asRequest (patch s a byte) socket = asRequest s socket := by
  obtain ⟨_, _, _, _, _, _, payload, destination, _, _⟩ := grant
  have outPayload i (fit : i < (arguments s).size.toNat) :
      a ≠ (arguments s).payload + BitVec.ofNat 64 i := by
    intro eq
    exact peer.2.2.1 ⟨actionRegion initial act, by simp [inputRegions], eq ▸ (payload i fit).1⟩
  have outDestination i (fit : i < (arguments s).destinationSize.toNat) :
      a ≠ (arguments s).destination + BitVec.ofNat 64 i := by
    intro eq
    exact peer.2.2.2.1 (.inl (eq ▸ (destination i fit).1))
  have argsEq : arguments (patch s a byte) = arguments s := rfl
  unfold asRequest
  simp only [argsEq]
  simp only [patch,
    show readBytes (patchMemory s.mem a byte) (arguments s).payload (arguments s).size.toNat =
      readBytes s.mem (arguments s).payload (arguments s).size.toNat from patch_readBytes _ _ _ _ _ outPayload,
    show readBytes (patchMemory s.mem a byte) (arguments s).destination (arguments s).destinationSize.toNat =
      readBytes s.mem (arguments s).destination (arguments s).destinationSize.toNat from patch_readBytes _ _ _ _ _ outDestination]

private theorem patch_send_return {api g table socket initial act a byte s} (c : Completion)
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp)) :
    api.sendReturn c (patch s a byte) = patch (api.sendReturn c s) a byte := by
  obtain ⟨_, _, _, _, _, _, _, _, stack, errno⟩ := grant
  have outside (p : Val) (listed : p ∈ [api.threadErrno, api.legacyErrno]) (i : Nat) (fit : i < 4) :
      a ≠ p + BitVec.ofNat 64 i :=
    fun eq => peer.2.2.2.1 (eq ▸ (errno p listed i fit).1)
  have same := patch_native_volatile (byte := byte) {api.sendVolatile with value := replyRegister c} peer stack
  cases c with
  | accepted => exact same
  | rejected code =>
    simp only [APIs.sendReturn, same]
    let result := ({api.sendVolatile with value := replyRegister (.rejected code)} : Volatile).finish s
    let value := code.toBitVec.zeroExtend 64
    have writeMemory :
        ((patchMemory s.mem a byte).writeN api.legacyErrno value 4).writeN api.threadErrno value 4 =
          patchMemory ((s.mem.writeN api.legacyErrno value 4).writeN api.threadErrno value 4) a byte := by
      rw [patch_writeN _ _ _ _ _ _ (outside _ (by simp)), patch_writeN _ _ _ _ _ _ (outside _ (by simp))]
    exact congrArg (fun m => {result with mem := m}) writeMemory

theorem Commute.send {api g table socket initial act a byte s c t}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp))
    (run : SendTransition api g table socket s (.returns c) (some t)) :
    SendTransition api g table socket (patch s a byte) (.returns c) (some (patch t a byte)) := by
  have request := patch_request (byte := byte) peer grant
  have state := patch_send_return (byte := byte) c peer grant
  obtain ⟨_, _, _, _, _, _, _, _, stack, _⟩ := grant
  cases run with
  | returns c pc live permitted slot errors own desc valid =>
    rw [← state]
    exact .returns c pc live permitted (patch_return_slot peer stack slot) errors own
      (by rw [request]; exact desc) (by rw [request]; exact valid)

theorem Commute.cancel {api g table socket initial act a byte s reason}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp))
    (run : SendTransition api g table socket s (.handsOff reason) none) :
    SendTransition api g table socket (patch s a byte) (.handsOff reason) none := by
  have request := patch_request (byte := byte) peer grant
  cases run with
  | cancelled reason enabled pc live permit own desc =>
    exact .cancelled reason enabled pc live permit own (by rw [request]; exact desc)

theorem Commute.errno {api g table socket initial act a byte s code t}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.errno s.rip api.threadErrno s.regs.rsp))
    (run : ErrnoTransition api g code s t) :
    ErrnoTransition api g code (patch s a byte) (patch t a byte) := by
  obtain ⟨_, _, _, _, tls, stack⟩ := grant
  have same := patch_native_volatile (byte := byte) {api.errnoVolatile with value := api.threadErrno} peer stack
  cases run with
  | returns pc live permit errno =>
    rw [← show api.errnoReturn (patch s a byte) = patch (api.errnoReturn s) a byte from same]
    refine .returns pc live (patch_return_slot peer stack permit) ?_
    change (patchMemory s.mem a byte).readN api.threadErrno 4 = _
    have outside (i : Nat) (fit : i < 4) : a ≠ api.threadErrno + BitVec.ofNat 64 i :=
      fun eq => peer.2.2.2.1 (.inr (.inr (.inl (eq ▸ (tls i fit).1))))
    rw [patch_readN _ _ _ _ _ outside]
    exact errno

private theorem completed_segment {base stop s t events}
    (run : Discv5.ShellSockaddr.X86_64.Completed .macos base stop s events t) :
    Discv5.ShellSockaddr.X86_64.Segment .macos base stop s events t ∧ t.rip = stop := by
  induction run with
  | returned pc => exact ⟨.nil _, pc⟩
  | next live away fetch _ ih => exact ⟨.next live away fetch ih.1, ih.2⟩

theorem Edge.commute {api g table socket initial act a byte s t p q trace effects}
    (entry : ScopedEntry api g table socket act initial)
    (peer : Peer api g initial act a)
    (run : Edge api g table socket initial.rip (continuation initial) p s trace effects q t)
    (allowed : ∀ o ∈ trace, Granted api g table socket initial act o) :
    Edge api g table socket initial.rip (continuation initial) p (patch s a byte) trace effects q (patch t a byte) := by
  cases run with
  | instruction site live away pc encoded exec =>
    cases site with
    | wrapper i =>
      have grant := allowed _ (List.mem_singleton_self _)
      obtain ⟨observed, stepEq⟩ := patch_user i s a byte live (peer_read peer grant.2.1)
        (peer_write peer grant.2.2)
      have fetched := patch_fetch (s := s) (site := .wrapper i) (byte := byte) peer
        (fun j fit => pc.symm ▸ entry.site_byte (.wrapper i) j fit)
      change Edge api g table socket initial.rip (continuation initial) p (patch s a byte)
        [.ordinary (observe s (siteInstr i))] [] p (patch t a byte)
      rw [← observed]
      exact .instruction (.wrapper i) live away pc (fetched.trans encoded)
        (stepEq.trans (congrArg (fun v => patch v a byte) exec))
  | child away pc done =>
    obtain ⟨child, returned⟩ := completed_segment done
    have path := commute_child byte peer (entry.textValid _ (by simp [textRegions])) child
      (fun o seen => allowed (.child o) (List.mem_map_of_mem seen))
    exact .child away pc (path.finish returned)
  | send away native =>
    have grant := allowed _ (List.mem_singleton_self _)
    have request := patch_request (byte := byte) peer grant
    rw [← request]
    exact .send (s := patch s a byte) away (Commute.send peer grant native)
  | errno away native =>
    exact .errno (s := patch s a byte) away (Commute.errno peer (allowed _ (List.mem_singleton_self _)) native)

theorem Replay.commute {api g table socket initial act a byte s t p q trace effects}
    (entry : ScopedEntry api g table socket act initial)
    (peer : Peer api g initial act a)
    (run : Replay api g table socket initial.rip (continuation initial) p s trace effects q t)
    (allowed : ∀ o ∈ trace, Granted api g table socket initial act o) :
    Replay api g table socket initial.rip (continuation initial) p (patch s a byte) trace effects q (patch t a byte) := by
  induction run with
  | empty => exact .empty _ _
  | extend edge _ ih =>
    exact .extend (edge.commute entry peer (fun o seen => allowed o (List.mem_append_left _ seen)))
      (ih (fun o seen => allowed o (List.mem_append_right _ seen)))

end Discv5.ShellSend.X86_64.MacOS
