import Proofs.Discv5ShellOpenARM64MacOSGate

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

open Discv5.ShellClose.Linux (Socket)

theorem stub_live (e : Entry ep owner) (op : Operation) :
    stub owner.pc op ≠ continuation owner := by
  intro eq
  apply e.returnOutside _ (stub_region owner op)
  rw [← eq]
  have valid := e.regions _ (List.mem_append_left _ (List.mem_append_left _ (stub_region owner op)))
  simpa only [BitVec.add_zero] using offset_in valid (i := 0) (by change 0 < 12; decide)

theorem Path.call {v n effects} (op : Operation)
    (p : Path s c s u v (callSite op) n effects) (e : Entry ep s) (h : Socket)
    (fresh : op ∉ visited effects)
    (args : arguments (gate s u c op) op = request (scratch s) ep h op)
    (loan : NativeLoan s (gate s u c op) op := by trivial) :
    Path s c s (finish s u c op) v (linkSlot op) (n + 14)
      (effects ++ [receipt (scratch s) ep h c.toExchange op]) := by
  obtain ⟨trace, prior, length⟩ := p.run
  have slot := prior.unvisited e op fresh
  have branch : (userProgram s.pc).evalInst (.bl (displacement op)) u = entered s u op := by
    change ((u.writeReg64 .lr (u.pc + 4)).setPC (u.pc + displacement op)) = _
    rw [p.pc, (branch_address _ _).1, (branch_address _ _).2]; rfl
  have progress : (entered s u op).pc =
      targetPC (layout s) c.replies (callSite op) u.pc (.bl (displacement op)) := by
    change stub s.pc op = u.pc + displacement op
    rw [p.pc, (branch_address _ _).1]
  have first := retire (c := c) e p.work.frame p.pc p.work.running
    (branch_decoded op) (by intro wrong; cases wrong) branch (progress := progress)
  have route := dispatchRun (s := entered s u op) e (frame_same_memory rfl p.work.frame)
    c op slot p.work.running rfl p.work.stack
  have keep (k : Operation) (ne : k ≠ op) : UntouchedSlot s (entered s u op) (finish s u c op) k :=
    Eq.trans (resume_slot e c args k) (api_other e c _ op k ne)
  have call := Guided.native (s := entered s u op) op rfl (stub_live e op)
    route (gate_entry e p.work loan) rfl keep (.done _)
  change Guided s c _ (_ ++ [.native (gate s u c op).pc host.tls (arguments (gate s u c op) op)])
    [observed c.toExchange op (arguments (gate s u c op) op)] (finish s u c op) at call
  rw [args] at call
  refine ⟨resume_working e (gate_work e p.work c op) args c, finish_link _ _ _ _, _,
    prior.append (first.append call), ?_⟩
  have cost : (loaderTrace s.pc (localBase s) op).length ≤ 12 := by
    unfold loaderTrace
    split <;> simp
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

omit host in
theorem visited_receipts (s : State) (ep : UDPEndpoint) (h : Socket) (c : Exchange)
    (ops : List Operation) : visited (ops.map (receipt (scratch s) ep h c)) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    unfold visited at *
    rw [List.map_cons, List.map_cons, ih]
    cases op <;> rfl

end Discv5.ShellOpen.ARM64.MacOS
