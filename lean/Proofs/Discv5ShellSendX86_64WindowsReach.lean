import Proofs.Discv5ShellSendX86_64WindowsBoundary
import Proofs.Discv5ShellSendX86_64WindowsImport
import Proofs.Discv5ShellSendX86_64WindowsReject

namespace Discv5.ShellSend.X86_64.Windows

open X86
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def sendPrefixTrace (s : Cpu) : List Observation :=
  destinationTrace s ++ argumentTrace s ++ importTrace s .sendto

theorem native_reachable {api g table socket endpoint payload initial}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) :
    ∃ trace t, Replay api g table socket initial.rip (continuation initial)
      .idle initial trace [] .idle t ∧ trace.length ≤ 58 ∧ t.rip = api.sendto ∧
      t.ms = none ∧ t.regs.rsp = initial.regs.rsp - 240 ∧
      t.mem.readSize .q t.regs.rsp = returnPC initial.rip .sendto ∧
      SendPermitted g t ∧ Frame api initial t ∧
      asRequest t socket = ⟨socket.descriptor, socket.identity,
        (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte,
        payload⟩ ∧ Linux.Saved initial t ∧ Linux.encodeEvent initial t {} ∧
        t.regs.r12 = initial.regs.rdx ∧ trace = sendPrefixTrace initial ∧
        arguments t = issuedArguments initial socket endpoint payload := by
  obtain ⟨_, start, startLen, startTrace⟩ := preamble entry
  obtain ⟨_, kind, kindLen, kindTrace⟩ := dispatch entry
  obtain ⟨_, call, callLen, callTrace⟩ := walkToChild entry
  obtain ⟨child, _, childRun, childLen, prepared, atChildReturn, layout, bytes, childSaved, childEvent, childTrace⟩ := child_outcome entry
  obtain ⟨_, family, familyLen, familyTrace⟩ := destination_step entry prepared atChildReturn
  let w := routeDestination child
  have wPrep : Prepared api initial w :=
    ⟨prepared.live, prepared.frame, prepared.stack, prepared.context, prepared.action, prepared.event⟩
  have atArgs : w.rip = initial.rip + 94 := by
    have value : child.regs.rax ≠ 0 := layout ▸ route_nonzero nonempty
    change (routeDestination child).rip = _
    have nz : child.regs.rax ≠ 0#64 := value
    simp [routeDestination, testDestination, setFamilyError, Cpu.setRip, nz, atChildReturn,
      BitVec.add_assoc]
  obtain ⟨_, argRun, argLen, argLive, argMem, argSP, atSendCall, argTrace⟩ :=
    setup_arguments entry wPrep.live wPrep.frame atArgs wPrep.stack wPrep.context wPrep.action
  let t := transfer (argumentSetup w) initial.rip api .sendto
  obtain ⟨imports, sp, callRet, stable, transferKeep⟩ :=
    transfer_replay entry .sendto .idle argLive argMem atSendCall (argSP.trans wPrep.stack)
  have combined := start.append (kind.append (call.append
    ((Replay.extend childRun (.empty _ _)).append (family.append (argRun.append imports)))))
  have amount : w.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length := layout
  have args := native_argument_values entry wPrep amount argMem
  have unmodified : Unchanged initial w t := (setup_unchanged entry wPrep).trans transferKeep
  obtain ⟨_, kept, event⟩ := unmodified.preserved entry wPrep.frame childSaved childEvent
  have atDestination (i : Nat) (fit : i < 32) :
      t.mem.read (sockaddrAddress initial + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec :=
    (unmodified.destination entry i fit).trans (bytes i fit)
  have eventAddr : t.regs.r12 = initial.regs.rdx :=
    (argumentSetup_effect w wPrep.live).2.2.2.2.2.2.2.2.trans wPrep.event
  refine ⟨_, t, combined, ?_, rfl, argLive, sp, callRet,
    send_permitted entry sp callRet args, stable, exact_request entry stable args atDestination,
    kept, event, eventAddr, ?_, args⟩
  · simp only [List.length_append, List.length_map, List.length_nil, importTrace, List.length_cons]
    omega
  · simp only [List.append_nil, startTrace, kindTrace, callTrace, childTrace, familyTrace, argTrace,
      sendPrefixTrace, destinationTrace, List.append_assoc]

end Discv5.ShellSend.X86_64.Windows
