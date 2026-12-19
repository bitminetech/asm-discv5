import ImportedProofs.Discv5OnHandshake.Plan

namespace Discv5.OnHandshake.Plan
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {α : Type} (r : Plan α) (i : Input) (j : Nat) (src : Source) (ks : SessionKeys)

def cost (xs : List (Part α)) := (xs.flatMap Part.localOps).length

@[simp] theorem join_cost (a b : List (Part α)) : cost (a ++ b) = cost a + cost b := by
  simp [cost]

@[simp] theorem local_cost (ops : List α) (xs : List (Part α)) :
    cost (.native ops :: xs) = ops.length + cost xs := by
  simp [cost,Part.localOps]

@[simp] theorem invoke_cost (p : Port) : cost (r.invoke p) = (r.call p).length := by
  simp [cost,invoke,Part.localOps]

@[simp] theorem exit_cost : cost r.exit = r.leave.length := by simp [cost,exit,Part.localOps]

def deliveryCost := (r.call .add).length + (r.call .dispatch).length + r.leave.length
def installCost := (r.call .put).length + (r.consume j).length + r.route.length + r.deliveryCost
def decryptCost := (r.call .openMessage).length + r.opened.length + r.installCost j
def deriveCost := (r.call .sender).length + (r.call .recipient).length +
  (r.call .derive).length + r.derived.length + r.decryptCost j
def verifyCost := (r.call .verify).length + r.invalid.length + r.verdict.length + r.deriveCost j
def compareCost := (r.call .equal).length + r.compare.length + r.supplied.length + r.verifyCost j
def recordCost := r.reserve.length + (r.call .decode).length + r.decoded.length + r.compareCost j
def tableCost := (r.call .node).length + r.lookup.length + r.cached.length + r.verifyCost j
def fullCost := r.enter.length + (r.call .probe).length + r.miss.length + r.slot.length +
  r.count.length + max (r.tableCost j) (r.recordCost j)

theorem delivery_cost : cost (r.deliver src) ≤ r.deliveryCost := by
  cases src <;> simp only [deliveryCost,deliver,join_cost,invoke_cost,exit_cost] <;> omega

theorem install_cost : cost (r.install j src) ≤ r.installCost j := by
  have := r.delivery_cost src
  simp only [installCost,install,join_cost,invoke_cost,local_cost]
  omega

theorem decrypt_cost : cost (r.decrypt i j src ks) ≤ r.decryptCost j := by
  have := r.install_cost j src
  have tail : r.leave.length ≤ r.installCost j := by unfold installCost deliveryCost; omega
  unfold decrypt
  split <;> simp only [decryptCost,join_cost,invoke_cost,local_cost,exit_cost] <;> omega

theorem derive_cost : cost (r.derive i j src) ≤ r.deriveCost j := by
  have tail : r.leave.length ≤ r.decryptCost j := by unfold decryptCost installCost deliveryCost; omega
  unfold derive
  split
  · rename_i keys _
    have := r.decrypt_cost i j src keys
    simp only [deriveCost,join_cost,invoke_cost,local_cost]
    omega
  · simp only [deriveCost,join_cost,invoke_cost,local_cost,exit_cost]
    omega

theorem verify_cost : cost (r.verify i j src) ≤ r.verifyCost j := by
  have tail : r.leave.length ≤ r.deriveCost j := by
    unfold deriveCost decryptCost installCost deliveryCost
    omega
  have := r.derive_cost i j src
  unfold verify
  split
  · simp only [verifyCost,join_cost,invoke_cost,local_cost,exit_cost]; omega
  · split <;> simp only [verifyCost,join_cost,invoke_cost,local_cost,exit_cost] <;> omega

theorem tail_cost : r.leave.length ≤ r.verifyCost j := by
  unfold verifyCost deriveCost decryptCost installCost deliveryCost
  omega

theorem table_cost : cost (r.table i j) ≤ r.tableCost j := by
  have tail := r.tail_cost j
  unfold table
  split
  · simp only [tableCost,join_cost,invoke_cost,local_cost,exit_cost]; omega
  · rename_i k _
    have := r.verify_cost i j (.cached k)
    simp only [tableCost,join_cost,invoke_cost,local_cost]; omega

theorem compare_cost : cost (r.compareId i j) ≤ r.compareCost j := by
  have tail := r.tail_cost j
  unfold compareId
  split
  · simp only [compareCost,join_cost,invoke_cost,local_cost,exit_cost]; omega
  · rename_i source _
    have := r.verify_cost i j source
    simp only [compareCost,join_cost,invoke_cost,local_cost]; omega

theorem record_cost : cost (r.record i j) ≤ r.recordCost j := by
  have tail : r.leave.length ≤ r.compareCost j := by have := r.tail_cost j; unfold compareCost; omega
  have := r.compare_cost i j
  unfold record
  split <;> simp only [recordCost,join_cost,invoke_cost,local_cost,exit_cost] <;> omega

theorem bounded {limit : Nat} (bound : ∀ k, r.fullCost k ≤ limit) :
    cost (r.parts i) ≤ limit := by
  unfold parts
  split
  · have h := bound 0
    have tail := r.tail_cost 0
    unfold fullCost tableCost at h
    simp only [join_cost,invoke_cost,local_cost,exit_cost]
    omega
  · rename_i k _
    have h := bound k
    have a := r.record_cost i k
    have b := r.table_cost i k
    unfold fullCost at h
    unfold select
    split <;> simp only [join_cost,invoke_cost,local_cost] <;> omega

end Discv5.OnHandshake.Plan
