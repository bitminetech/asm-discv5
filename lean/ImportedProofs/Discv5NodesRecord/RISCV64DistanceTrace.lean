import ImportedProofs.Discv5NodesRecord.RISCV64PortTrace

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Machine} {g : AdmitLoad l p base s} {h : AdmitLoad l p base t}

open Discv5.LogDistance.RISCV64 (readNodeId idByte)

private theorem same_id {m n : LinuxMapping} {ptr : Address}
    (same : readNodeId m ptr = readNodeId n ptr) (i : Nat) (hi : i < 32) :
    idByte m ptr i = idByte n ptr i := by
  exact (NodeAdd.RISCV64.node_id_byte m ptr hi).symm.trans
    ((congrArg (fun node => NodeAdd.idBytes node i) same).trans
      (NodeAdd.RISCV64.node_id_byte n ptr hi))

open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

private theorem distance_args (l : Layout) (base : Address) (s : Machine) :
    let c := sendDistance l base s
    LogDistance.RISCV64.pointer c = l.request.base ∧
      LogDistance.RISCV64.rightPointer c = l.output.base := by
  intro c
  have args : c.regs.get? .x10 = some l.request.base ∧ c.regs.get? .x11 = some l.output.base := by
    constructor
    all_goals
      unfold c sendDistance called
      dsimp only
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
  simp [LogDistance.RISCV64.pointer,LogDistance.RISCV64.rightPointer,args.1,args.2]

theorem DistanceVisit.trace {ta tb : List LogDistance.RISCV64.Access} {xs ys : List Address}
    (valid : l.Valid) (initial : Initial l (reader p s) q) (other : Initial l (reader p t) q)
    (a : DistanceVisit d r q g u y ta xs) (b : DistanceVisit d r q h v z tb ys) : ta = tb := by
  obtain ⟨ea,ua,_,da,_,ca,ma,fa,_⟩ := a
  obtain ⟨eb,ub,_,db,_,cb,mb,fb,_⟩ := b
  have responder := (request_inputs valid initial fa).1.trans (request_inputs valid other fb).1.symm
  have nodeA : readNodeId (view p ua) l.output.base = decodedId r :=
    ca.resident.pub.node_id (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi)
  have nodeB : readNodeId (view p ub) l.output.base = decodedId r :=
    cb.resident.pub.node_id (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi)
  have node := nodeA.trans nodeB.symm
  have mapA : view p ua = view p (sendDistance l base u) := by
    unfold view
    rw [ma]
  have mapB : view p ub = view p (sendDistance l base v) := by
    unfold view
    rw [mb]
  rw [mapA,mapB] at responder node
  have abi := RISCV64.discv5_log_distance.equal.abi
  have pair := RISCV64.discv5_log_distance.equal.publicTrace
  simp only [LogDistance.RISCV64.requirements] at abi pair
  have stackA := (abi _ _ _ _ _ ea da).2.1
  have stackB := (abi _ _ _ _ _ eb db).2.1
  have sp := ca.sp.trans cb.sp.symm
  rw [stackA,stackB] at sp
  apply pair _ _ _ _ _ _ _ _ _ ea eb _ da db
  obtain ⟨la,ra⟩ := distance_args l base u
  obtain ⟨lb,rb⟩ := distance_args l base v
  refine ⟨⟨la.trans lb.symm,ra.trans rb.symm,?_,sp⟩,?_⟩
  · apply Option.some.inj
    rw [← da.2.1,← db.2.1,ca.pc,cb.pc]
  · intro i hi
    rw [la,lb,ra,rb]
    exact ⟨same_id responder i hi,same_id node i hi⟩

end Discv5.NodesRecord.RISCV64
